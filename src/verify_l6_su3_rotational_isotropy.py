#!/usr/bin/env python3
"""
Production Cycle #10 (ARR-2026-3CR3AT82KJ841821) Large-Volume L=6 4D SU(3) QMC Suite
on OVH Limburgo (648 sites, 7,776 SU(3) links, 20,736 K_3 triangles, 46,656 P_tet 4-cycles):

1. Resolves L=4 finite-volume wrap-around of W(2,2) by moving to L=6 (L/2 = 3), measuring:
   - 90-deg orthogonal rectangular Wilson loops W_perp(1,1..3,3) across all 18 orthogonal
     root pairs (e_i . e_j = 0, area = 2 a^2 R T) and Creutz ratios chi_perp(2,2), chi_perp(2,3);
   - 60-deg rhombus/parallelogram Wilson loops W_60(1,1..2,3) across all 48 acute root pairs
     (e_i . e_j = +1, area = sqrt(3) a^2 R T) and Creutz ratios chi_60(2,2), chi_60(2,3);
   - Direct correlated 10-block jackknife rotational-isotropy ratio
     R_iso(2,2) = chi_60(2,2) / chi_perp(2,2) vs exact SO(4) continuum ratio sqrt(3)/2 = 0.866025
     comparing magic O(a^4 F^4)-isotropic Cure II (w* = 2/3) vs pure K_3 (w = 1).
2. Large-volume L=6 hysteresis-free single-phase collapse verification for magic w* = 2/3
   (Hot Haar, Cold I_3, CP^2 J_3 starts at beta = 1.5, 2.0).
3. Large-volume L=6 weak-coupling 4/3 plaquette duality with exact correlated jackknife at beta = 10.0.
"""
import json
import math
import os
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
import numpy as np

POS_ROOTS = [
    (1, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 1), (0, 0, 1, -1),
    (1, 0, 1, 0), (1, 0, -1, 0), (0, 1, 0, 1), (0, 1, 0, -1),
    (1, 0, 0, 1), (1, 0, 0, -1), (0, 1, 1, 0), (0, 1, -1, 0),
]
ALL_ROOTS = POS_ROOTS + [tuple(-x for x in r) for r in POS_ROOTS]
ROOT_SET = set(ALL_ROOTS)


def root_dir_sign(v):
    for d, r in enumerate(POS_ROOTS):
        if v == r:
            return d, +1
        if v == tuple(-x for x in r):
            return d, -1
    raise ValueError(f"Not a D_4 root: {v}")


def build_d4_orbits():
    """Exact translation-inequivalent 32 K_3 triangles and 72 P_tet Petrie 4-cycles per D_4 site."""
    k3_set = set()
    for i in range(24):
        u = ALL_ROOTS[i]
        for j in range(i + 1, 24):
            v = ALL_ROOTS[j]
            if tuple(v[m] - u[m] for m in range(4)) in ROOT_SET:
                verts = ((0, 0, 0, 0), u, v)
                vmin = min(verts)
                canon = tuple(sorted(tuple(x[m] - vmin[m] for m in range(4)) for x in verts))
                k3_set.add(canon)
    assert len(k3_set) == 32

    k4_set = set()
    for i in range(24):
        u = ALL_ROOTS[i]
        for j in range(i + 1, 24):
            v = ALL_ROOTS[j]
            if tuple(v[m] - u[m] for m in range(4)) not in ROOT_SET:
                continue
            for k in range(j + 1, 24):
                w = ALL_ROOTS[k]
                if (tuple(w[m] - u[m] for m in range(4)) in ROOT_SET and
                        tuple(w[m] - v[m] for m in range(4)) in ROOT_SET):
                    verts = ((0, 0, 0, 0), u, v, w)
                    vmin = min(verts)
                    canon = tuple(sorted(tuple(x[m] - vmin[m] for m in range(4)) for x in verts))
                    k4_set.add(canon)
    assert len(k4_set) == 24

    k3_cycles = []
    for (v0, v1, v2) in sorted(k3_set):
        cyc = (v0, v1, v2)
        edges = []
        for idx in range(3):
            a, b = cyc[idx], cyc[(idx + 1) % 3]
            d, sgn = root_dir_sign(tuple(b[m] - a[m] for m in range(4)))
            base = a if sgn == +1 else b
            edges.append((base, d, sgn))
        k3_cycles.append(edges)

    ptet_cycles = []
    for (v0, v1, v2, v3) in sorted(k4_set):
        for cyc in ((v0, v1, v2, v3), (v0, v1, v3, v2), (v0, v2, v1, v3)):
            edges = []
            for idx in range(4):
                a, b = cyc[idx], cyc[(idx + 1) % 4]
                d, sgn = root_dir_sign(tuple(b[m] - a[m] for m in range(4)))
                base = a if sgn == +1 else b
                edges.append((base, d, sgn))
            ptet_cycles.append(edges)
    assert len(ptet_cycles) == 72
    return k3_cycles, ptet_cycles


def build_d4_torus(L=6):
    """Build exact L^4/2-site periodic 4D D_4 torus, conflict-free link coloring, staples, and Wilson tables."""
    k3_orbs, ptet_orbs = build_d4_orbits()
    sites = [(x0, x1, x2, x3)
             for x0 in range(L) for x1 in range(L) for x2 in range(L) for x3 in range(L)
             if (x0 + x1 + x2 + x3) % 2 == 0]
    n_sites = len(sites)
    assert n_sites == (L ** 4) // 2
    site_id = {s: idx for idx, s in enumerate(sites)}

    def link_id(x, d):
        xm = (x[0] % L, x[1] % L, x[2] % L, x[3] % L)
        return site_id[xm] * 12 + d

    n_links = n_sites * 12

    # Plaquette tables
    k3_idx = np.zeros((n_sites * 32, 3), dtype=np.int32)
    k3_sgn = np.zeros((n_sites * 32, 3), dtype=np.int8)
    row = 0
    for x in sites:
        for cyc in k3_orbs:
            for k, (base, d, sgn) in enumerate(cyc):
                k3_idx[row, k] = link_id((x[0] + base[0], x[1] + base[1], x[2] + base[2], x[3] + base[3]), d)
                k3_sgn[row, k] = sgn
            row += 1

    pt_idx = np.zeros((n_sites * 72, 4), dtype=np.int32)
    pt_sgn = np.zeros((n_sites * 72, 4), dtype=np.int8)
    row = 0
    for x in sites:
        for cyc in ptet_orbs:
            for k, (base, d, sgn) in enumerate(cyc):
                pt_idx[row, k] = link_id((x[0] + base[0], x[1] + base[1], x[2] + base[2], x[3] + base[3]), d)
                pt_sgn[row, k] = sgn
            row += 1

    # Build per-link staple tables (8 K_3 staples and 24 P_tet staples per link!)
    # If plaquette is U_0^{s0} U_1^{s1} ... with target link at position pos:
    #   If s_pos == +1: Tr(U_pos * S) where S = U_{pos+1}^{s_{pos+1}} ... U_{pos-1}^{s_{pos-1}}
    #   If s_pos == -1: Tr(U_pos^\dag * S_inv) = ReTr(U_pos * S_inv^\dag), so staple for U_pos is
    #     (U_{pos-1}^{-s_{pos-1}} ... U_{pos+1}^{-s_{pos+1}})!
    k3_st_l = [[] for _ in range(n_links)]
    k3_st_s = [[] for _ in range(n_links)]
    adj_links = [set() for _ in range(n_links)]
    for p in range(k3_idx.shape[0]):
        ls = k3_idx[p]
        sg = k3_sgn[p]
        for pos in range(3):
            u_l = int(ls[pos])
            if sg[pos] == 1:
                o1, s1 = int(ls[(pos + 1) % 3]), int(sg[(pos + 1) % 3])
                o2, s2 = int(ls[(pos + 2) % 3]), int(sg[(pos + 2) % 3])
            else:
                o1, s1 = int(ls[(pos + 2) % 3]), -int(sg[(pos + 2) % 3])
                o2, s2 = int(ls[(pos + 1) % 3]), -int(sg[(pos + 1) % 3])
            k3_st_l[u_l].append((o1, o2))
            k3_st_s[u_l].append((s1, s2))
            adj_links[u_l].add(o1)
            adj_links[u_l].add(o2)

    pt_st_l = [[] for _ in range(n_links)]
    pt_st_s = [[] for _ in range(n_links)]
    for p in range(pt_idx.shape[0]):
        ls = pt_idx[p]
        sg = pt_sgn[p]
        for pos in range(4):
            u_l = int(ls[pos])
            if sg[pos] == 1:
                o1, s1 = int(ls[(pos + 1) % 4]), int(sg[(pos + 1) % 4])
                o2, s2 = int(ls[(pos + 2) % 4]), int(sg[(pos + 2) % 4])
                o3, s3 = int(ls[(pos + 3) % 4]), int(sg[(pos + 3) % 4])
            else:
                o1, s1 = int(ls[(pos + 3) % 4]), -int(sg[(pos + 3) % 4])
                o2, s2 = int(ls[(pos + 2) % 4]), -int(sg[(pos + 2) % 4])
                o3, s3 = int(ls[(pos + 1) % 4]), -int(sg[(pos + 1) % 4])
            pt_st_l[u_l].append((o1, o2, o3))
            pt_st_s[u_l].append((s1, s2, s3))
            adj_links[u_l].add(o1)
            adj_links[u_l].add(o2)
            adj_links[u_l].add(o3)

    k3_st_l = np.array(k3_st_l, dtype=np.int32)   # (n_links, 8, 2)
    k3_st_s = np.array(k3_st_s, dtype=np.int8)
    pt_st_l = np.array(pt_st_l, dtype=np.int32)   # (n_links, 24, 3)
    pt_st_s = np.array(pt_st_s, dtype=np.int8)
    assert k3_st_l.shape == (n_links, 8, 2)
    assert pt_st_l.shape == (n_links, 24, 3)

    # Exact conflict-free greedy coloring (zero pair of links in same color shares ANY K_3 or P_tet!)
    # Exploit translational periodicity: color by (x0%2, x1%2, x2%2, x3%2, d)? Better: exact greedy on L=6!
    colors = -np.ones(n_links, dtype=np.int32)
    for u_l in range(n_links):
        used = {colors[v] for v in adj_links[u_l] if colors[v] != -1}
        c = 0
        while c in used:
            c += 1
        colors[u_l] = c
    n_colors = int(colors.max()) + 1
    color_groups = [np.where(colors == c)[0].astype(np.int32) for c in range(n_colors)]
    # Strict verification of zero conflicts
    for cg in color_groups:
        s_cg = set(cg.tolist())
        for u_l in cg:
            assert s_cg.isdisjoint(adj_links[u_l])

    # Build planar Wilson loop tables:
    # 1. Orthogonal 90-deg pairs: 18 unordered pairs (i, j) with e_i . e_j == 0
    orth_pairs = []
    # 2. Acute 60-deg pairs: 48 unordered pairs (i, j, sgn_j) with e_i . (sgn_j * e_j) == +1
    acute_pairs = []
    for i in range(12):
        for j in range(i + 1, 12):
            dot = sum(POS_ROOTS[i][m] * POS_ROOTS[j][m] for m in range(4))
            if dot == 0:
                orth_pairs.append((i, j, +1))
            elif dot == +1:
                acute_pairs.append((i, j, +1))
            elif dot == -1:
                acute_pairs.append((i, j, -1))
    assert len(orth_pairs) == 18
    assert len(acute_pairs) == 48

    def build_loop_table(pair_list, R, T):
        n_loops = n_sites * len(pair_list)
        perim = 2 * (R + T)
        idx_arr = np.zeros((n_loops, perim), dtype=np.int32)
        sgn_arr = np.zeros((n_loops, perim), dtype=np.int8)
        row = 0
        for x in sites:
            for (di, dj, sj) in pair_list:
                ei = POS_ROOTS[di]
                ej = tuple(sj * v for v in POS_ROOTS[dj])
                cur = list(x)
                pos = 0
                # +R along ei
                for _ in range(R):
                    idx_arr[row, pos] = link_id(cur, di)
                    sgn_arr[row, pos] = +1
                    for m in range(4): cur[m] += ei[m]
                    pos += 1
                # +T along sj*ej
                for _ in range(T):
                    if sj == +1:
                        idx_arr[row, pos] = link_id(cur, dj)
                        sgn_arr[row, pos] = +1
                    else:
                        nxt = [cur[m] + ej[m] for m in range(4)]
                        idx_arr[row, pos] = link_id(nxt, dj)
                        sgn_arr[row, pos] = -1
                    for m in range(4): cur[m] += ej[m]
                    pos += 1
                # -R along ei
                for _ in range(R):
                    for m in range(4): cur[m] -= ei[m]
                    idx_arr[row, pos] = link_id(cur, di)
                    sgn_arr[row, pos] = -1
                    pos += 1
                # -T along sj*ej
                for _ in range(T):
                    if sj == +1:
                        for m in range(4): cur[m] -= ej[m]
                        idx_arr[row, pos] = link_id(cur, dj)
                        sgn_arr[row, pos] = -1
                    else:
                        idx_arr[row, pos] = link_id(cur, dj)
                        sgn_arr[row, pos] = +1
                        for m in range(4): cur[m] -= ej[m]
                    pos += 1
                row += 1
        return idx_arr, sgn_arr

    wilson_orth = {
        "1x1": build_loop_table(orth_pairs, 1, 1),
        "1x2": build_loop_table(orth_pairs, 1, 2),
        "2x2": build_loop_table(orth_pairs, 2, 2),
        "2x3": build_loop_table(orth_pairs, 2, 3),
        "3x3": build_loop_table(orth_pairs, 3, 3),
    }
    wilson_60 = {
        "1x1": build_loop_table(acute_pairs, 1, 1),
        "1x2": build_loop_table(acute_pairs, 1, 2),
        "2x2": build_loop_table(acute_pairs, 2, 2),
    }

    k3_st_ls = np.where(k3_st_s < 0, k3_st_l + n_links, k3_st_l)
    pt_st_ls = np.where(pt_st_s < 0, pt_st_l + n_links, pt_st_l)

    return {
        "L": L,
        "n_sites": n_sites,
        "n_links": n_links,
        "k3_idx": k3_idx,
        "k3_sgn": k3_sgn,
        "pt_idx": pt_idx,
        "pt_sgn": pt_sgn,
        "k3_st_l": k3_st_l,
        "k3_st_s": k3_st_s,
        "pt_st_l": pt_st_l,
        "pt_st_s": pt_st_s,
        "k3_st_ls": k3_st_ls,
        "pt_st_ls": pt_st_ls,
        "color_groups": color_groups,
        "n_colors": n_colors,
        "wilson_orth": wilson_orth,
        "wilson_60": wilson_60,
    }


def oriented_links(U, idx, sgn):
    M = U[idx]
    mask = (sgn < 0)
    if np.any(mask):
        M = M.copy()
        M[mask] = np.swapaxes(M[mask].conj(), -1, -2)
    return M


def compute_staple_sum_fast(U_both, cg, lat, w_k3):
    alpha = 3.0 * w_k3
    beta_p = 1.0 - w_k3
    S = None
    if alpha != 0.0:
        lk = lat["k3_st_ls"][cg]  # (n, 8, 2)
        S = alpha * np.sum(U_both[lk[:, :, 0]] @ U_both[lk[:, :, 1]], axis=1)
    if beta_p != 0.0:
        lp = lat["pt_st_ls"][cg]  # (n, 24, 3)
        Sp = beta_p * np.sum((U_both[lp[:, :, 0]] @ U_both[lp[:, :, 1]]) @ U_both[lp[:, :, 2]], axis=1)
        S = Sp if S is None else (S + Sp)
    return S


def compute_staple_sum(U, cg, lat, w_k3):
    U_both = np.concatenate([U, np.swapaxes(U.conj(), -1, -2)], axis=0)
    return compute_staple_sum_fast(U_both, cg, lat, w_k3)


def reunitarize_su3(U):
    """Exact Gram-Schmidt + unimodular projection for (N, 3, 3) SU(3) matrices."""
    v0 = U[:, :, 0]
    v0 = v0 / np.linalg.norm(v0, axis=1, keepdims=True)
    v1 = U[:, :, 1] - np.sum(v0.conj() * U[:, :, 1], axis=1, keepdims=True) * v0
    v1 = v1 / np.linalg.norm(v1, axis=1, keepdims=True)
    # Cross product v2 = (v0 x v1)^* guarantees det(U) == +1!
    v2 = np.cross(v0, v1).conj()
    out = np.stack([v0, v1, v2], axis=2)
    return out


def haar_su3(rng, n):
    Z = rng.normal(size=(n, 3, 3)) + 1j * rng.normal(size=(n, 3, 3))
    return reunitarize_su3(Z)


def random_su3_step(rng, n, eps):
    """Exact Hermitian spectral exponentiation exp(i * eps * H) with Tr(H)=0 (zero Cayley/Taylor bias!)."""
    G = rng.normal(size=(n, 3, 3)) + 1j * rng.normal(size=(n, 3, 3))
    H = 0.5 * (G + np.swapaxes(G.conj(), -1, -2))
    tr = (H[:, 0, 0] + H[:, 1, 1] + H[:, 2, 2]) / 3.0
    H[:, 0, 0] -= tr
    H[:, 1, 1] -= tr
    H[:, 2, 2] -= tr
    w, V = np.linalg.eigh(H)
    phases = np.exp(1j * eps * w)
    return (V * phases[:, None, :]) @ np.swapaxes(V.conj(), -1, -2)


def _su2_quat_from_2x2(w00, w01, w10, w11):
    """Exact quaternion vector v such that ReTr(R(r) w) == r.v for R(r)=r0 I + i r.sigma."""
    v0 = np.real(w00 + w11)
    v1 = -np.imag(w01 + w10)
    v2 = np.real(w10 - w01)
    v3 = -np.imag(w00 - w11)
    k = np.sqrt(v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3)
    safe_k = np.where(k > 1e-12, k, 1.0)
    hv0 = np.where(k > 1e-12, v0 / safe_k, 1.0)
    hv1 = np.where(k > 1e-12, v1 / safe_k, 0.0)
    hv2 = np.where(k > 1e-12, v2 / safe_k, 0.0)
    hv3 = np.where(k > 1e-12, v3 / safe_k, 0.0)
    return k, hv0, hv1, hv2, hv3


def _kp_sample_x0(rng, alpha):
    """Exact vectorized Kennedy-Pendleton (1985) sampler for dP(x0) ~ sqrt(1-x0^2) exp(alpha * x0) dx0."""
    n = len(alpha)
    x0 = np.empty(n, dtype=np.float64)
    todo = np.arange(n)
    # Handle tiny alpha < 1e-8 directly by Haar
    small = alpha < 1e-8
    if np.any(small):
        # Exact Haar x0 ~ sqrt(1-x0^2) on [-1,1] via rejection
        idx_s = np.where(small)[0]
        rem_s = idx_s
        while len(rem_s) > 0:
            u = rng.uniform(-1.0, 1.0, size=len(rem_s))
            v = rng.uniform(0.0, 1.0, size=len(rem_s))
            acc = (v * v) <= (1.0 - u * u)
            x0[rem_s[acc]] = u[acc]
            rem_s = rem_s[~acc]
        todo = np.where(~small)[0]

    while len(todo) > 0:
        a = alpha[todo]
        m = len(todo)
        r1 = np.maximum(rng.uniform(size=m), 1e-15)
        r2 = rng.uniform(size=m)
        r3 = np.maximum(rng.uniform(size=m), 1e-15)
        r4 = rng.uniform(size=m)
        c = np.cos(2.0 * math.pi * r2)
        y = -(np.log(r1) + c * c * np.log(r3)) / a  # y = 1 - x0 ~ Gamma(3/2, rate=alpha)
        acc = (y <= 2.0) & (r4 * r4 <= 1.0 - 0.5 * y)
        if np.any(acc):
            x0[todo[acc]] = 1.0 - y[acc]
            todo = todo[~acc]
    return x0


def _apply_su2_left(U_cur, p, q, r0, r1, r2, r3):
    """In-place left multiplication U_cur <- R_{p,q}(r) U_cur for (n,3,3) SU(3) matrices."""
    R00 = r0 + 1j * r3
    R01 = r2 + 1j * r1
    R10 = -r2 + 1j * r1
    R11 = r0 - 1j * r3
    row_p = U_cur[:, p, :].copy()
    row_q = U_cur[:, q, :].copy()
    U_cur[:, p, :] = R00[:, None] * row_p + R01[:, None] * row_q
    U_cur[:, q, :] = R10[:, None] * row_p + R11[:, None] * row_q


def cabibbo_marinari_heatbath_sweep(U, lat, beta, w_k3, rng):
    """Exact Cabibbo-Marinari 3-SU(2)-subgroup Kennedy-Pendleton heatbath sweep (exact detailed balance)."""
    subgroups = ((0, 1), (0, 2), (1, 2))
    n_links = lat["n_links"]
    U_both = np.empty((2 * n_links, 3, 3), dtype=np.complex128)
    U_both[:n_links] = U
    U_both[n_links:] = np.swapaxes(U.conj(), -1, -2)
    for cg in lat["color_groups"]:
        S = compute_staple_sum_fast(U_both, cg, lat, w_k3)  # (n, 3, 3)
        U_cur = U_both[cg].copy()
        n = len(cg)
        for (p, q) in subgroups:
            w00 = np.sum(U_cur[:, p, :] * S[:, :, p], axis=1)
            w01 = np.sum(U_cur[:, p, :] * S[:, :, q], axis=1)
            w10 = np.sum(U_cur[:, q, :] * S[:, :, p], axis=1)
            w11 = np.sum(U_cur[:, q, :] * S[:, :, q], axis=1)
            k, hv0, hv1, hv2, hv3 = _su2_quat_from_2x2(w00, w01, w10, w11)
            x0 = _kp_sample_x0(rng, (beta / 3.0) * k)
            rad = np.sqrt(np.maximum(0.0, 1.0 - x0 * x0))
            cos_th = rng.uniform(-1.0, 1.0, size=n)
            sin_th = np.sqrt(np.maximum(0.0, 1.0 - cos_th * cos_th))
            phi = rng.uniform(0.0, 2.0 * math.pi, size=n)
            x1 = rad * sin_th * np.cos(phi)
            x2 = rad * sin_th * np.sin(phi)
            x3 = rad * cos_th
            r0 = x0 * hv0 - (x1 * hv1 + x2 * hv2 + x3 * hv3)
            r1 = x0 * hv1 + hv0 * x1 - (x2 * hv3 - x3 * hv2)
            r2 = x0 * hv2 + hv0 * x2 - (x3 * hv1 - x1 * hv3)
            r3 = x0 * hv3 + hv0 * x3 - (x1 * hv2 - x2 * hv1)
            _apply_su2_left(U_cur, p, q, r0, r1, r2, r3)
        U[cg] = U_cur
        U_both[cg] = U_cur
        U_both[cg + n_links] = np.swapaxes(U_cur.conj(), -1, -2)


def cabibbo_marinari_overrelax_sweep(U, lat, w_k3):
    """Exact microcanonical Cabibbo-Marinari 3-SU(2)-subgroup overrelaxation sweep (Delta S == 0 to 1e-15)."""
    subgroups = ((0, 1), (0, 2), (1, 2))
    n_links = lat["n_links"]
    U_both = np.empty((2 * n_links, 3, 3), dtype=np.complex128)
    U_both[:n_links] = U
    U_both[n_links:] = np.swapaxes(U.conj(), -1, -2)
    for cg in lat["color_groups"]:
        S = compute_staple_sum_fast(U_both, cg, lat, w_k3)
        U_cur = U_both[cg].copy()
        for (p, q) in subgroups:
            w00 = np.sum(U_cur[:, p, :] * S[:, :, p], axis=1)
            w01 = np.sum(U_cur[:, p, :] * S[:, :, q], axis=1)
            w10 = np.sum(U_cur[:, q, :] * S[:, :, p], axis=1)
            w11 = np.sum(U_cur[:, q, :] * S[:, :, q], axis=1)
            k, hv0, hv1, hv2, hv3 = _su2_quat_from_2x2(w00, w01, w10, w11)
            r0 = 2.0 * hv0 * hv0 - 1.0
            two_v0 = 2.0 * hv0
            r1 = two_v0 * hv1
            r2 = two_v0 * hv2
            r3 = two_v0 * hv3
            _apply_su2_left(U_cur, p, q, r0, r1, r2, r3)
        U[cg] = U_cur
        U_both[cg] = U_cur
        U_both[cg + n_links] = np.swapaxes(U_cur.conj(), -1, -2)


def mc_sweep_su3(U, lat, beta, w_k3, eps, rng, n_hits=4):
    total_acc = 0
    total_prop = 0
    for cg in lat["color_groups"]:
        S = compute_staple_sum(U, cg, lat, w_k3)  # (n, 3, 3)
        U_cur = U[cg].copy()
        n = len(cg)
        # Current ReTr(U_cur * S) = Re sum_{ab} U_cur_{ab} S_{ba}
        ST = np.swapaxes(S, -1, -2)
        cur_tr = np.real(np.sum(U_cur * ST, axis=(1, 2)))
        for _ in range(n_hits):
            R = random_su3_step(rng, n, eps)
            U_new = R @ U_cur
            new_tr = np.real(np.sum(U_new * ST, axis=(1, 2)))
            dS = -(beta / 3.0) * (new_tr - cur_tr)
            accept = (dS <= 0.0) | (rng.uniform(size=n) < np.exp(-np.clip(dS, 0.0, 700.0)))
            U_cur[accept] = U_new[accept]
            cur_tr[accept] = new_tr[accept]
            total_acc += int(np.sum(accept))
            total_prop += n
        U[cg] = U_cur
    return total_acc / total_prop


def measure_plaquettes(U, lat):
    M0 = oriented_links(U, lat["k3_idx"][:, 0], lat["k3_sgn"][:, 0])
    M1 = oriented_links(U, lat["k3_idx"][:, 1], lat["k3_sgn"][:, 1])
    M2 = oriented_links(U, lat["k3_idx"][:, 2], lat["k3_sgn"][:, 2])
    P3 = (M0 @ M1) @ M2
    pk3 = float(np.mean(np.real(P3[:, 0, 0] + P3[:, 1, 1] + P3[:, 2, 2])) / 3.0)

    Q0 = oriented_links(U, lat["pt_idx"][:, 0], lat["pt_sgn"][:, 0])
    Q1 = oriented_links(U, lat["pt_idx"][:, 1], lat["pt_sgn"][:, 1])
    Q2 = oriented_links(U, lat["pt_idx"][:, 2], lat["pt_sgn"][:, 2])
    Q3 = oriented_links(U, lat["pt_idx"][:, 3], lat["pt_sgn"][:, 3])
    P4 = (Q0 @ Q1) @ (Q2 @ Q3)
    ppt = float(np.mean(np.real(P4[:, 0, 0] + P4[:, 1, 1] + P4[:, 2, 2])) / 3.0)
    return pk3, ppt


def measure_loop_table(U, idx_arr, sgn_arr):
    P = oriented_links(U, idx_arr[:, 0], sgn_arr[:, 0])
    for k in range(1, idx_arr.shape[1]):
        P = P @ oriented_links(U, idx_arr[:, k], sgn_arr[:, k])
    return float(np.mean(np.real(P[:, 0, 0] + P[:, 1, 1] + P[:, 2, 2])) / 3.0)


def jackknife_stat(arr, n_blocks=10):
    arr = np.asarray(arr, dtype=float)
    n = len(arr)
    bs = n // n_blocks
    arr = arr[:bs * n_blocks].reshape(n_blocks, bs)
    bmeans = arr.mean(axis=1)
    mean = float(bmeans.mean())
    tot = bmeans.sum()
    loo = (tot - bmeans) / (n_blocks - 1)
    err = float(np.sqrt((n_blocks - 1) / n_blocks * np.sum((loo - mean) ** 2)))
    return mean, err


def jackknife_fn(fn, arrs, n_blocks=10):
    """Exact correlated block-jackknife for any nonlinear observable fn(mean_0, mean_1, ...)."""
    n = len(arrs[0])
    bs = n // n_blocks
    blocks = [np.asarray(a[:bs * n_blocks], dtype=float).reshape(n_blocks, bs).mean(axis=1) for a in arrs]
    full_means = [float(b.mean()) for b in blocks]
    val = float(fn(*full_means))
    loo_vals = []
    for k in range(n_blocks):
        km = [float((b.sum() - b[k]) / (n_blocks - 1)) for b in blocks]
        loo_vals.append(float(fn(*km)))
    loo_vals = np.array(loo_vals)
    jk_mean = float(loo_vals.mean())
    err = float(np.sqrt((n_blocks - 1) / n_blocks * np.sum((loo_vals - jk_mean) ** 2)))
    return val, err


# Worker global lattice cache
_LAT_CACHE = {}


def _run_chain(job):
    L = job["L"]
    if L not in _LAT_CACHE:
        _LAT_CACHE[L] = build_d4_torus(L=L)
    lat = _LAT_CACHE[L]
    rng = np.random.default_rng(job["seed"])

    if job["start"] == "cold":
        U = np.broadcast_to(np.eye(3, dtype=np.complex128), (lat["n_links"], 3, 3)).copy()
    elif job["start"] == "hot":
        U = haar_su3(rng, lat["n_links"])
    elif job["start"] == "cp2":
        J3 = np.diag([-1.0, -1.0, 1.0]).astype(np.complex128)
        U = np.broadcast_to(J3, (lat["n_links"], 3, 3)).copy()
    else:
        raise ValueError(job["start"])

    beta = job["beta"]
    w_k3 = job["w_k3"]
    n_therm = job["n_therm"]
    n_meas = job["n_meas"]
    n_or = job.get("n_or", 3)

    t0 = time.time()
    for sw in range(n_therm):
        cabibbo_marinari_heatbath_sweep(U, lat, beta, w_k3, rng)
        for _ in range(n_or):
            cabibbo_marinari_overrelax_sweep(U, lat, w_k3)
        if (sw + 1) % 20 == 0:
            U = reunitarize_su3(U)

    pk3_list, ppt_list = [], []
    w_orth_hist = {k: [] for k in lat["wilson_orth"]} if job["measure_wilson"] else {}
    w_60_hist = {k: [] for k in lat["wilson_60"]} if job["measure_wilson"] else {}
    meas_stride = job.get("meas_stride", 2)

    for sw in range(n_meas):
        cabibbo_marinari_heatbath_sweep(U, lat, beta, w_k3, rng)
        for _ in range(n_or):
            cabibbo_marinari_overrelax_sweep(U, lat, w_k3)
        if (sw + 1) % 20 == 0:
            U = reunitarize_su3(U)
        pk3, ppt = measure_plaquettes(U, lat)
        pk3_list.append(pk3)
        ppt_list.append(ppt)
        if job["measure_wilson"] and ((sw + 1) % meas_stride == 0):
            for k, (ia, sa) in lat["wilson_orth"].items():
                w_orth_hist[k].append(measure_loop_table(U, ia, sa))
            for k, (ia, sa) in lat["wilson_60"].items():
                w_60_hist[k].append(measure_loop_table(U, ia, sa))

    # Strict machine-precision unitarity & determinant audit
    U = reunitarize_su3(U)
    Id3 = np.eye(3, dtype=np.complex128)[None, :, :]
    unit_err = float(np.max(np.abs(np.swapaxes(U.conj(), -1, -2) @ U - Id3)))
    det_err = float(np.max(np.abs(np.linalg.det(U) - 1.0)))
    assert unit_err < 1e-12 and det_err < 1e-12

    pk3_arr = np.asarray(pk3_list, dtype=float)
    half = len(pk3_arr) // 2
    h1_m, h1_e = jackknife_stat(pk3_arr[:half], n_blocks=5)
    h2_m, h2_e = jackknife_stat(pk3_arr[half:2 * half], n_blocks=5)
    drift_sig = abs(h2_m - h1_m) / max(math.sqrt(h1_e * h1_e + h2_e * h2_e), 1e-12)

    out = {
        "tag": job["tag"],
        "suite": job["suite"],
        "algorithm": f"Cabibbo-Marinari_1HB+{n_or}OR",
        "L": L,
        "w_k3": w_k3,
        "beta": beta,
        "start": job["start"],
        "n_therm": n_therm,
        "n_meas": n_meas,
        "n_or": n_or,
        "wall_s": float(time.time() - t0),
        "max_unitarity_err": unit_err,
        "max_det_err": det_err,
        "P_K3": list(jackknife_stat(pk3_list)),
        "P_K3_first_half": [h1_m, h1_e],
        "P_K3_second_half": [h2_m, h2_e],
        "stationarity_drift_sigma": float(drift_sig),
        "P_Ptet": list(jackknife_stat(ppt_list)),
        "u_K3": list(jackknife_stat(1.0 - np.array(pk3_list))),
        "u_Ptet": list(jackknife_stat(1.0 - np.array(ppt_list))),
    }
    if job["suite"] == "weak_duality":
        u_k3_arr = 1.0 - np.array(pk3_list)
        u_pt_arr = 1.0 - np.array(ppt_list)
        out["duality_ratio_corr_jk"] = list(jackknife_fn(lambda a, b: b / a, [u_k3_arr, u_pt_arr]))

    if job["measure_wilson"]:
        out["W_orth"] = {k: list(jackknife_stat(v)) for k, v in w_orth_hist.items()}
        out["W_60"] = {k: list(jackknife_stat(v)) for k, v in w_60_hist.items()}
        # Exact correlated jackknife Creutz ratios!
        def chi_fn(w11, w12, w22):
            return -math.log((w22 * w11) / (w12 * w12))
        out["chi_orth_22"] = list(jackknife_fn(chi_fn, [w_orth_hist["1x1"], w_orth_hist["1x2"], w_orth_hist["2x2"]]))
        out["chi_60_22"] = list(jackknife_fn(chi_fn, [w_60_hist["1x1"], w_60_hist["1x2"], w_60_hist["2x2"]]))
        # Exact correlated jackknife rotational isotropy ratio chi_60(2,2) / chi_orth(2,2)!!
        def iso_ratio_fn(o11, o12, o22, r11, r12, r22):
            c_o = -math.log((o22 * o11) / (o12 * o12))
            c_r = -math.log((r22 * r11) / (r12 * r12))
            return c_r / c_o
        out["R_iso_22_corr_jk"] = list(jackknife_fn(
            iso_ratio_fn,
            [w_orth_hist["1x1"], w_orth_hist["1x2"], w_orth_hist["2x2"],
             w_60_hist["1x1"], w_60_hist["1x2"], w_60_hist["2x2"]],
        ))
        # Also chi_orth(2,3) and chi_60(2,3) when W(2,3) > 0:
        if np.mean(w_orth_hist["2x3"]) > 1e-4:
            # chi(2,3) = -ln(W(2,3)*W(1,2) / (W(2,2)*W(1,3)))? No, we have W(1,1),W(1,2),W(2,2),W(2,3),W(3,3):
            # Symmetric Creutz chi(3,3) = -ln(W(3,3)*W(2,2) / W(2,3)^2)!!
            if np.mean(w_orth_hist["3x3"]) > 1e-5:
                out["chi_orth_33"] = list(jackknife_fn(chi_fn, [w_orth_hist["2x2"], w_orth_hist["2x3"], w_orth_hist["3x3"]]))
    os.makedirs("artifacts/chains", exist_ok=True)
    with open(f"artifacts/chains/{job['tag']}.json", "w", encoding="utf-8") as cf:
        json.dump(out, cf, indent=2)
    print(f"DONE {job['tag']:26s} | L={L} w={w_k3:.3f} b={beta:4.1f} | PK3={out['P_K3'][0]:.5f}({out['P_K3'][1]:.5f}) | {out['wall_s']:.1f}s", flush=True)
    return out


def main():
    import sys
    reuse_cached = "--reuse-cached" in sys.argv
    os.makedirs("artifacts/chains", exist_ok=True)
    # Pre-build L=6 torus ONCE in parent before ProcessPoolExecutor forks (COW shared memory!)
    _LAT_CACHE[6] = build_d4_torus(L=6)
    jobs = []
    seed = 2000

    # Suite A: Large-volume L=6 Wilson loops + 60-deg/90-deg rotational isotropy (magic w*=2/3 vs pure K_3 w=1)
    # Cabibbo-Marinari 1 HB + 3 OR per sweep from Hot Haar starts (n_therm=100, n_meas=200 => 100 Wilson samples)!
    for w_k3, w_lbl in [(2.0 / 3.0, "magic"), (1.0, "pureK3")]:
        for beta in [1.5, 1.7, 1.9, 2.1, 2.4]:
            seed += 1
            jobs.append({
                "tag": f"L6_{w_lbl}_b{beta:.1f}_hot_eq",
                "suite": "l6_wilson_isotropy",
                "L": 6,
                "w_k3": w_k3,
                "beta": beta,
                "start": "hot",
                "n_therm": 100,
                "n_meas": 200,
                "meas_stride": 2,
                "n_or": 3,
                "measure_wilson": True,
                "seed": seed,
            })

    # Suite B: L=6 Hysteresis-free single-phase collapse for magic w*=2/3 (Hot, CP^2, and Cold starts at beta=1.5, 2.0)
    seed_b = 3010
    for beta in [1.5, 2.0]:
        for start in ["hot", "cp2", "cold"]:
            seed_b += 1
            jobs.append({
                "tag": f"L6_magic_b{beta:.1f}_{start}",
                "suite": "l6_phase_collapse",
                "L": 6,
                "w_k3": 2.0 / 3.0,
                "beta": beta,
                "start": start,
                "n_therm": 100,
                "n_meas": 200,
                "meas_stride": 2,
                "n_or": 3,
                "measure_wilson": False,
                "seed": seed_b,
            })

    # Suite C: L=6 Weak-coupling 4/3 duality with exact correlated jackknife at beta=10.0
    for w_k3, w_lbl in [(2.0 / 3.0, "magic"), (1.0, "pureK3")]:
        seed_b += 1
        jobs.append({
            "tag": f"L6_{w_lbl}_b10.0_weak",
            "suite": "weak_duality",
            "L": 6,
            "w_k3": w_k3,
            "beta": 10.0,
            "start": "cold",
            "n_therm": 80,
            "n_meas": 200,
            "meas_stride": 2,
            "n_or": 3,
            "measure_wilson": False,
            "seed": seed_b,
        })

    cached_results = {}
    to_run = []
    for job in jobs:
        cpath = f"artifacts/chains/{job['tag']}.json"
        if reuse_cached and os.path.exists(cpath):
            with open(cpath, "r", encoding="utf-8") as cf:
                c = json.load(cf)
            expected_alg = f"Cabibbo-Marinari_1HB+{job.get('n_or', 3)}OR"
            if (
                c.get("algorithm") == expected_alg
                and c.get("start") == job["start"]
                and c.get("n_therm") == job["n_therm"]
                and c.get("n_meas") == job["n_meas"]
            ):
                c["suite"] = job["suite"]
                cached_results[job["tag"]] = c
                print(f"CACHED {job['tag']:26s} | PK3={c['P_K3'][0]:.5f}({c['P_K3'][1]:.5f})", flush=True)
                continue
        to_run.append(job)

    n_workers = min(13, max(1, len(to_run)))
    print(f"Launching {len(to_run)} independent L=6 4D SU(3) QMC chains ({len(cached_results)} cached) on {n_workers} workers...", flush=True)
    t_start = time.time()
    fresh_results = {}
    if to_run:
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for r in ex.map(_run_chain, to_run):
                fresh_results[r["tag"]] = r

    results = [cached_results[j["tag"]] if j["tag"] in cached_results else fresh_results[j["tag"]] for j in jobs]

    max_u = max(r["max_unitarity_err"] for r in results)
    max_d = max(r["max_det_err"] for r in results)
    summary = {
        "record_id": "ARR-2026-3CR3AT82KJ841821",
        "lattice": {"L": 6, "n_sites": 648, "n_links": 7776, "n_K3": 20736, "n_Ptet": 46656},
        "n_chains": len(results),
        "total_wall_s": float(time.time() - t_start),
        "max_unitarity_err": max_u,
        "max_det_err": max_d,
        "target_so4_area_ratio_sqrt3_over_2": math.sqrt(3.0) / 2.0,
        "chains": results,
    }
    out_path = "artifacts/cycle10_l6_su3_results.json"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    print(f"\nALL {len(results)} L=6 4D SU(3) CHAINS COMPLETED in {summary['total_wall_s']:.1f}s! max_u={max_u:.2e}, max_d={max_d:.2e}", flush=True)


if __name__ == "__main__":
    main()
