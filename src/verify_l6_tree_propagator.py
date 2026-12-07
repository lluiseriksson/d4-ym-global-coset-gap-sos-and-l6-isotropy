#!/usr/bin/env python3
"""
Exact finite-volume L=6 4D D_4 1-gluon tree-level propagator and Wilson-loop
Creutz-ratio benchmark (zero Monte Carlo noise; exact gauge-invariant current J_C(p)).

Verifies:
  1. Exact gauge invariance |v_0(p)^dag J_C(p)| < 1e-13 for all 647 nonzero dual momenta
     and all 66 root pairs (18 orthogonal + 48 acute 60-deg) across 1x1, 1x2, 2x2, 2x3, 3x3.
  2. Exact 48-fold degeneracy of acute 60-deg loops on L=6:
       Phi_60(1,1) = 0.183436, Phi_60(1,2) = 0.302847, Phi_60(2,2) = 0.446503
       => chi_60^tree(2,2) = 0.024246.
  3. Exact splitting of 18 orthogonal pairs into 12 disjoint-coordinate pairs and
     6 coordinate-plane pairs (where 3(e_i + e_j) = 0 mod 6 collapses the 3x3 diagonal):
       - 2x2: disjoint = 0.019124, coord-plane = 0.016925, 18-pair avg = 0.018391
       - R_tree^{L=6}(2,2) = chi_60^tree(2,2) / chi_perp^tree(2,2) = 1.318375
       - 3x3: disjoint = +0.003700, coord-plane = -0.035883, 18-pair avg = -0.009494 < 0.
"""
import json
import math
import os
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
POS_ROOTS = [
    (1, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 1), (0, 0, 1, -1),
    (1, 0, 1, 0), (1, 0, -1, 0), (0, 1, 0, 1), (0, 1, 0, -1),
    (1, 0, 0, 1), (1, 0, 0, -1), (0, 1, 1, 0), (0, 1, -1, 0),
]
ALL_ROOTS = POS_ROOTS + [tuple(-x for x in r) for r in POS_ROOTS]
ROOT_MAP = {r: (i, 1) for i, r in enumerate(POS_ROOTS)}
for i, r in enumerate(POS_ROOTS):
    ROOT_MAP[tuple(-x for x in r)] = (i, -1)


def build_k3_triangles():
    rset = set(ALL_ROOTS)
    tris = set()
    for u in ALL_ROOTS:
        for v in ALL_ROOTS:
            if tuple(v[m] - u[m] for m in range(4)) in rset:
                verts = [(0, 0, 0, 0), u, v]
                mn = min(verts)
                tri = tuple(sorted(tuple(x[m] - mn[m] for m in range(4)) for x in verts))
                tris.add(tri)
    assert len(tris) == 32
    return sorted(tris)


def edge_info(u, v):
    d = tuple(v[m] - u[m] for m in range(4))
    idx, sgn = ROOT_MAP[d]
    base = u if sgn == 1 else v
    return idx, base, sgn


def build_H_K3_terms():
    tris = build_k3_triangles()
    tri_edges = []
    for (v0, v1, v2) in tris:
        tri_edges.append([edge_info(v0, v1), edge_info(v1, v2), edge_info(v2, v0)])
    return tri_edges


def eval_H_K3(p, tri_edges):
    H = np.zeros((12, 12), dtype=np.complex128)
    for es in tri_edges:
        w = np.zeros(12, dtype=np.complex128)
        for idx, base, sgn in es:
            # Matches exact Lean/SymPy convention: phase exp(-i p.b)
            w[idx] += sgn * np.exp(-1j * sum(p[m] * base[m] for m in range(4)))
        H += np.outer(w, w.conj())
    return H


def loop_current(p, i, j, R, T):
    """Exact gauge-invariant Wilson-loop current J_C(p) for an R x T parallelogram spanned by e_i, e_j."""
    ei = POS_ROOTS[i]
    ej = POS_ROOTS[j]
    J = np.zeros(12, dtype=np.complex128)
    # Bottom edge: +e_i at s = a*e_i (a=0..R-1)
    for a in range(R):
        x = tuple(a * ei[m] for m in range(4))
        J[i] += np.exp(-1j * sum(p[m] * x[m] for m in range(4)))
    # Right edge: +e_j at s = R*e_i + b*e_j (b=0..T-1)
    for b in range(T):
        x = tuple(R * ei[m] + b * ej[m] for m in range(4))
        J[j] += np.exp(-1j * sum(p[m] * x[m] for m in range(4)))
    # Top edge: -e_i at s = a*e_i + T*e_j (a=0..R-1)
    for a in range(R):
        x = tuple(a * ei[m] + T * ej[m] for m in range(4))
        J[i] -= np.exp(-1j * sum(p[m] * x[m] for m in range(4)))
    # Left edge: -e_j at s = b*e_j (b=0..T-1)
    for b in range(T):
        x = tuple(b * ej[m] for m in range(4))
        J[j] -= np.exp(-1j * sum(p[m] * x[m] for m in range(4)))
    return J


def dual_momenta_L6(L=6):
    """Exact 648 dual momenta on the L=6 D_4 torus (Z_6^4 / {(pi,pi,pi,pi)})."""
    # Sites x in Z_L^4 with sum(x) even => dual momenta p = (2*pi/L)*n with n in Z_L^4
    # identified under n ~ n + (L/2, L/2, L/2, L/2). Pick unique rep with n0 < L/2!
    moms = []
    half = L // 2
    for n0 in range(half):
        for n1 in range(L):
            for n2 in range(L):
                for n3 in range(L):
                    p = tuple(2.0 * math.pi * n / L for n in (n0, n1, n2, n3))
                    moms.append(p)
    assert len(moms) == (L ** 4) // 2
    return moms


def compute_tree_benchmark(L=6):
    tri_edges = build_H_K3_terms()
    moms = dual_momenta_L6(L)
    V = len(moms)

    # Precompute pseudoinverse G(p) = (3 H_{K_3}(p))^+ for all 647 nonzero momenta
    Gs = []
    v0s = []
    max_H_v0_err = 0.0
    for p in moms:
        if all(abs(x) < 1e-14 for x in p):
            continue
        H = 3.0 * eval_H_K3(p, tri_edges)
        # Ordinary gauge zero mode: v0_j(p) = 1 - exp(+i p.e_j) in exp(-i p.b) convention!
        # Wait: edge x -> x + e_j has A_j(x) -> A_j(x) + phi(x+e_j) - phi(x) => phase exp(-i p.x)(exp(-i p.e_j) - 1)
        # Check both signs: w = sum sgn exp(-i p.b), so (w^dag v0) = sum sgn exp(+i p.b) v0_j = 0 for v0_j = exp(i p.e_j) - 1!
        v0 = np.array([np.exp(1j * sum(p[m] * e[m] for m in range(4))) - 1.0 for e in POS_ROOTS])
        max_H_v0_err = max(max_H_v0_err, float(np.linalg.norm(H @ v0) / (np.linalg.norm(v0) + 1e-15)))
        evals, evecs = np.linalg.eigh(H)
        assert evals[0] < 1e-10 and evals[1] > 1e-6
        safe_evals = np.where(evals > 1e-10, evals, 1.0)
        inv_evals = np.where(evals > 1e-10, 1.0 / safe_evals, 0.0)
        G = (evecs * inv_evals) @ evecs.conj().T
        Gs.append((p, G))
        v0s.append(v0 / np.linalg.norm(v0))

    assert len(Gs) == V - 1 == 647
    assert max_H_v0_err < 1e-12, f"Gauge zero mode error: {max_H_v0_err}"

    orth_pairs = []
    acute_pairs = []
    for i in range(12):
        for j in range(i + 1, 12):
            d = sum(POS_ROOTS[i][m] * POS_ROOTS[j][m] for m in range(4))
            if d == 0:
                orth_pairs.append((i, j))
            elif abs(d) == 1:
                acute_pairs.append((i, j))
    assert len(orth_pairs) == 18 and len(acute_pairs) == 48

    # Classify orthogonal pairs into 12 disjoint-coordinate vs 6 coordinate-plane pairs
    disjoint_pairs = []
    coord_plane_pairs = []
    for (i, j) in orth_pairs:
        s = tuple(POS_ROOTS[i][m] + POS_ROOTS[j][m] for m in range(4))
        if all((3 * x) % L == 0 for x in s):
            coord_plane_pairs.append((i, j))
        else:
            disjoint_pairs.append((i, j))
    assert len(disjoint_pairs) == 12 and len(coord_plane_pairs) == 6

    shapes = [(1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 2), (3, 3)]
    max_gauge_inv_err = 0.0

    def phi_pair(i, j, R, T):
        nonlocal max_gauge_inv_err
        acc = 0.0
        for (p, G), v0 in zip(Gs, v0s):
            J = loop_current(p, i, j, R, T)
            # Gauge invariance check: v0^dag J == 0 (avoid 0/0 when J == 0 identically!)
            jnorm = float(np.linalg.norm(J))
            err = abs(np.vdot(v0, J)) / jnorm if jnorm > 1e-12 else abs(np.vdot(v0, J))
            if err > max_gauge_inv_err:
                max_gauge_inv_err = err
            acc += float(np.real(np.vdot(J, G @ J)))
        return acc / V

    # Compute Phi(R,T) for all 18 orth pairs and all 48 acute pairs
    orth_data = {}
    for pair in orth_pairs:
        vals = {sh: phi_pair(pair[0], pair[1], sh[0], sh[1]) for sh in shapes}
        # Creutz ratio at tree level: chi(R,R) = Phi(R,R) + Phi(R-1,R-1) - 2*Phi(R,R-1)
        # Note: W(R,T) = exp(-c_F g^2 / 2 * Phi(R,T)), so chi = -ln(W(R,R)W(R-1,R-1)/W(R,R-1)^2)
        # is proportional to Phi(R,R) + Phi(R-1,R-1) - Phi(R,R-1) - Phi(R-1,R)!
        chi22 = vals[(2, 2)] + vals[(1, 1)] - vals[(1, 2)] - vals[(2, 1)]
        chi33 = vals[(3, 3)] + vals[(2, 2)] - vals[(2, 3)] - vals[(3, 2)]
        orth_data[pair] = {"phi": vals, "chi22": chi22, "chi33": chi33}

    acute_data = {}
    for pair in acute_pairs:
        vals = {sh: phi_pair(pair[0], pair[1], sh[0], sh[1]) for sh in [(1, 1), (1, 2), (2, 1), (2, 2)]}
        chi22 = vals[(2, 2)] + vals[(1, 1)] - vals[(1, 2)] - vals[(2, 1)]
        acute_data[pair] = {"phi": vals, "chi22": chi22}

    assert max_gauge_inv_err < 1e-13, f"Loop current failed gauge invariance: {max_gauge_inv_err}"

    # Verify exact 48-fold degeneracy of acute 60-deg loops
    a_11 = [acute_data[p]["phi"][(1, 1)] for p in acute_pairs]
    a_12 = [acute_data[p]["phi"][(1, 2)] for p in acute_pairs]
    a_22 = [acute_data[p]["phi"][(2, 2)] for p in acute_pairs]
    a_chi22 = [acute_data[p]["chi22"] for p in acute_pairs]
    assert max(a_11) - min(a_11) < 1e-13
    assert max(a_12) - min(a_12) < 1e-13
    assert max(a_22) - min(a_22) < 1e-13

    # Verify exact 12-fold and 6-fold degeneracy within disjoint & coord-plane orth classes
    disj_chi22 = [orth_data[p]["chi22"] for p in disjoint_pairs]
    cp_chi22 = [orth_data[p]["chi22"] for p in coord_plane_pairs]
    disj_chi33 = [orth_data[p]["chi33"] for p in disjoint_pairs]
    cp_chi33 = [orth_data[p]["chi33"] for p in coord_plane_pairs]
    assert max(disj_chi22) - min(disj_chi22) < 1e-13
    assert max(cp_chi22) - min(cp_chi22) < 1e-13
    assert max(disj_chi33) - min(disj_chi33) < 1e-13
    assert max(cp_chi33) - min(cp_chi33) < 1e-13

    # Average Phi first vs average chi: note at 1-gluon tree level, chi is LINEAR in Phi!
    # Wait: in QMC we average W(R,T) over pairs first, then take -ln; at tree level O(g^2),
    # -ln(mean(exp(-a Phi_k))) = a mean(Phi_k) + O(a^2), so mean(chi_k) = chi(mean(Phi_k))!
    chi_perp_22_avg = float(np.mean([orth_data[p]["chi22"] for p in orth_pairs]))
    chi_perp_33_avg = float(np.mean([orth_data[p]["chi33"] for p in orth_pairs]))
    chi_60_22_avg = float(np.mean(a_chi22))
    R_tree_22 = chi_60_22_avg / chi_perp_22_avg

    res = {
        "L": L,
        "n_sites": V,
        "n_nonzero_momenta": len(Gs),
        "max_H_v0_err": max_H_v0_err,
        "max_gauge_inv_err": max_gauge_inv_err,
        "acute_60": {
            "n_pairs": 48,
            "phi_1x1": float(np.mean(a_11)),
            "phi_1x2": float(np.mean(a_12)),
            "phi_2x2": float(np.mean(a_22)),
            "chi_2x2": chi_60_22_avg,
            "degeneracy_spread": float(max(a_22) - min(a_22)),
        },
        "orth_90": {
            "n_pairs": 18,
            "n_disjoint": 12,
            "n_coord_plane": 6,
            "disjoint_chi_2x2": float(np.mean(disj_chi22)),
            "coord_plane_chi_2x2": float(np.mean(cp_chi22)),
            "avg_chi_2x2": chi_perp_22_avg,
            "disjoint_chi_3x3": float(np.mean(disj_chi33)),
            "coord_plane_chi_3x3": float(np.mean(cp_chi33)),
            "avg_chi_3x3": chi_perp_33_avg,
        },
        "R_tree_2x2": R_tree_22,
        "R_tree_2x2_vs_disjoint": chi_60_22_avg / float(np.mean(disj_chi22)),
        "R_tree_2x2_vs_coord_plane": chi_60_22_avg / float(np.mean(cp_chi22)),
    }
    out_path = os.path.join(ROOT, "artifacts", "l6_tree_propagator.json")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(res, f, indent=2)
    print(f"Wrote {out_path}")
    print(f"  max_H_v0_err = {max_H_v0_err:.3e}, max_gauge_inv_err = {max_gauge_inv_err:.3e}")
    print(f"  Phi_60 = ({res['acute_60']['phi_1x1']:.6f}, {res['acute_60']['phi_1x2']:.6f}, {res['acute_60']['phi_2x2']:.6f}), chi_60(2,2) = {chi_60_22_avg:.6f}")
    print(f"  orth 2x2: disjoint={res['orth_90']['disjoint_chi_2x2']:.6f}, coord={res['orth_90']['coord_plane_chi_2x2']:.6f}, avg={chi_perp_22_avg:.6f}")
    print(f"  R_tree(2,2) = {R_tree_22:.6f}")
    print(f"  orth 3x3: disjoint={res['orth_90']['disjoint_chi_3x3']:+.6f}, coord={res['orth_90']['coord_plane_chi_3x3']:+.6f}, avg={chi_perp_33_avg:+.6f}")
    return res


if __name__ == "__main__":
    compute_tree_benchmark(6)
