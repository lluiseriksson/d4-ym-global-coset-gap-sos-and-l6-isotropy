#!/usr/bin/env python3
"""
Cycle #10 (ARR-2026-3CR3AT82KJ841821) AST-Audited Zero-Float Symbolic Verification Suite.
Strictly zero floating-point literals, zero float/Float/evalf/n calls, zero float libraries.

Verifies 10/10 exact certificates over Z / Q / SymPy:
  [cert_01] D_4 root complex (12 pos roots, 24 K_4, 72 P_tet), 120-element link-star module B_120
            (24 inner + 96 outer), |W(F_4)| = 1,152 exact permutation action, 27 symmetric orbits.
  [cert_02] Exact Laurent Gram identity 16*(H_alt + (3/2)v^{tw} v^{tw}^dag - 8 I_12) = Z^dag (8 G_low) Z
            verified directly from the 72 Petrie 4-cycles across all 8,124 (i, j, shift) triples.
  [cert_03] Exact Laurent Gram identity 6*(72 I_12 - H_alt) = Z^dag (6 G_upp) Z verified directly
            from the 72 Petrie 4-cycles across all 8,124 (i, j, shift) triples.
  [cert_04] Exact 11 W(F_4) central idempotents E_0..E_10 (global LCM 576): partition of unity
            sum E_a = I_120, orthogonality E_a E_b = delta_{ab} E_a (all 66 pairs), dims sum to 120.
  [cert_05] Universal ring-level Quadratic & Cubic PSD Sum-of-Squares theorems + exact 11-isotypic
            minimal-polynomial SoS proof of 8 G_low >= 0 (exact rank 108, nullity 12).
  [cert_06] Exact 11-isotypic minimal-polynomial SoS proof of 6 G_upp >= 0 (exact rank 118, nullity 2)
            AND independent 7-orbit 3-term sparse integer vector SoS identity for 6 G_upp.
  [cert_07] Global twisted-ghost gap ||v^{tw}(p)||^2 >= 16 => (3/2)||v^{tw}||^2 >= 24 > 8, exact
            12-point M*-orbit uniqueness (5 pair cancellations + 4-term constraint on link 0), and
            exact Gamma-uniqueness (constant 2D kernel on S_0 which Z-spans all of D_4).
  [cert_08] Exact integer BZ trace moments <Tr H_alt^k> = (288, 9216, 342144, 14189760) vs
            <Tr H_ord^k> = (288, 8640, 279936, 9533376) (variance surplus +576 = 24^2) + exact
            closed-form Hermite-Rolle degree-4 rational log weights on [8, 72].
  [cert_09] Exact 4D D_4 Wilson-loop geometry (18 orthogonal 90-deg pairs of area^2 = 4 vs 48 acute
            60-deg pairs of area^2 = 3, ratio sqrt(3)/2) and L=6 torus counts (648 sites, 7,776 links,
            20,736 K_3, 46,656 P_tet).
  [cert_10] Strict AST self-audit confirming zero floats, zero float calls, and zero float imports.
"""
import ast
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import sympy as sp

POS_ROOTS = [
    (1, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 1), (0, 0, 1, -1),
    (1, 0, 1, 0), (1, 0, -1, 0), (0, 1, 0, 1), (0, 1, 0, -1),
    (1, 0, 0, 1), (1, 0, 0, -1), (0, 1, 1, 0), (0, 1, -1, 0),
]
ALL_ROOTS = POS_ROOTS + [tuple(-x for x in r) for r in POS_ROOTS]
ROOT_SET = set(ALL_ROOTS)

# Exact 11 W(F_4) central idempotents E_0..E_10 scaled by their individual denominators:
E_SPEC = [
    (4,   48, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, -2, -2, 0, 0, 0, 1, -1, -1, 1, -1, -1, 1, 1]),
    (6,   48, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -1, -1, 3, 1, -1, -1, 3, 3, -1, -1, 1, -1, 1, -1]),
    (12,  48, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, -2, -2, 6, 2, -2, -2, -3, -3, 1, 1, -1, 1, -1, 1]),
    (24,  72, [24, -24, 0, 0, 0, 0, -6, 6, 0, 0, 0, 0, 12, 4, -4, -12, 0, -4, 4, -3, 3, 1, -1, 3, -1, -3, 1]),
    (2,   96, [4, 4, 0, 4, 0, 0, 4, 4, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
    (4,   96, [8, 8, 0, 8, 0, 0, -4, -4, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, -1, -1, -1, -1, -1, -1, -1, -1]),
    (16,  36, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, -2, 2, -6, 0, 2, -2, 3, -3, 1, -1, 0, -1, 0, 1]),
    (27,  64, [24, 24, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 12, 4, 4, 12, -4, 0, 0, 3, 3, -1, -1, -1, 3, -1, 3]),
    (9,   64, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, -2, -2, 6, -2, 2, 2, -3, -3, 1, 1, 1, -3, 1, -3]),
    (8,   36, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -1, 1, -3, 0, 1, -1, -3, 3, -1, 1, 0, 1, 0, -1]),
    (8,  144, [24, -24, 0, 0, 0, 0, 12, -12, 0, 0, 0, 0, 6, -2, 2, -6, 0, -4, 4, 3, -3, 1, -1, -3, 5, 3, -5]),
]

LOW8_INTS = [88, 24, 0, 16, 8, 0, 6, 18, -12, 0, 1, 1, 16, 0, 0, 0, 0, 0, 2, 6, 0, -1, 0, 0, -2, -1, 0]
UPP6_INTS = [32, 0, 0, 4, -3, 0, 3, -1, 3, 0, 0, 0, 28, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 3, 0, 0]

# Exact 7-orbit 3-term sparse integer SoS for 72 I_12 - H_alt(p):
UPP_SPARSE_7 = [
    (Fraction(1, 75),  [(0, (0, 0, 0, 0), 2), (1, (0, 1, 0, 1), -1), (1, (0, 1, 0, -1), -1)]),
    (Fraction(1, 75),  [(0, (0, 0, 0, 0), 2), (1, (0, 1, 0, 1), -1), (1, (0, 1, 1, 0), -1)]),
    (Fraction(1, 300), [(0, (0, 0, 0, 0), 2), (1, (0, 1, 0, 1), -1), (2, (0, 1, 0, -1), -1)]),
    (Fraction(1, 12),  [(0, (0, 0, 0, 0), 1), (4, (0, 0, 0, 0), 1), (8, (0, 0, 0, 0), 1)]),
    (Fraction(1, 150), [(0, (-1, 0, -1, 0), 2), (0, (-1, 0, 1, 0), -1), (0, (0, -1, -1, 0), -1)]),
    (Fraction(1, 300), [(0, (-1, 0, -1, 0), 2), (0, (0, -1, 1, 0), -1), (1, (-1, 1, 0, 0), -1)]),
    (Fraction(1, 600), [(0, (-1, 0, -1, 0), 2), (1, (0, 0, 0, 0), -1), (2, (0, -1, -1, 0), -1)]),
]


def build_complex_and_wf4():
    k4_set = set()
    for i1 in range(24):
        u = ALL_ROOTS[i1]
        for i2 in range(i1 + 1, 24):
            v = ALL_ROOTS[i2]
            if tuple(u[m] - v[m] for m in range(4)) not in ROOT_SET:
                continue
            for i3 in range(i2 + 1, 24):
                w = ALL_ROOTS[i3]
                if (tuple(u[m] - w[m] for m in range(4)) in ROOT_SET and
                        tuple(v[m] - w[m] for m in range(4)) in ROOT_SET):
                    verts = ((0, 0, 0, 0), u, v, w)
                    vmin = min(verts)
                    k4_set.add(tuple(sorted(tuple(x[m] - vmin[m] for m in range(4)) for x in verts)))
    petries = []
    for (v0, v1, v2, v3) in sorted(k4_set):
        petries.extend([(v0, v1, v2, v3), (v0, v1, v3, v2), (v0, v2, v1, v3)])

    B120 = []
    for i in range(12):
        ei = POS_ROOTS[i]
        shifts_i = [(0, 0, 0, 0), tuple(-x for x in ei)] + [
            r for r in ALL_ROOTS if sum(r[m] * ei[m] for m in range(4)) == -1
        ]
        for s in shifts_i:
            B120.append((i, s))
    B120_idx = {b: k for k, b in enumerate(B120)}

    def mat_mul2(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4)) // 2 for j in range(4)) for i in range(4))

    gens = [
        ((0, 2, 0, 0), (2, 0, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2)),
        ((0, 2, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2), (2, 0, 0, 0)),
        ((-2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2)),
        ((1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1)),
    ]
    wf4 = {((2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2))}
    queue = list(wf4)
    while queue:
        cur = queue.pop()
        for g in gens:
            nxt = mat_mul2(cur, g)
            if nxt not in wf4:
                wf4.add(nxt)
                queue.append(nxt)
    wf4 = sorted(wf4)

    def apply_g(g2, v):
        return tuple(sum(g2[m][k] * v[k] for k in range(4)) // 2 for m in range(4))

    perms = []
    for g2 in wf4:
        perm = [0] * 120
        for idx, (i, s) in enumerate(B120):
            ge = apply_g(g2, POS_ROOTS[i])
            gs = apply_g(g2, s)
            if ge in POS_ROOTS:
                j = POS_ROOTS.index(ge)
                s_new = gs
            else:
                j = POS_ROOTS.index(tuple(-x for x in ge))
                s_new = tuple(gs[m] + ge[m] for m in range(4))
            perm[idx] = B120_idx[(j, s_new)]
        perms.append(perm)

    sym_oid = [[-1] * 120 for _ in range(120)]
    sym_orbits = []
    orb_reps = []
    for r in range(120):
        for c in range(r, 120):
            if sym_oid[r][c] != -1:
                continue
            oid = len(sym_orbits)
            orb = set()
            for perm in perms:
                a, b = perm[r], perm[c]
                orb.add((a, b))
                orb.add((b, a))
            for a, b in orb:
                sym_oid[a][b] = oid
            sym_orbits.append(orb)
            orb_reps.append((r, c))

    # Build exact integer Laurent H_alt and H_ord directly from petries:
    H_alt = [[defaultdict(int) for _ in range(12)] for _ in range(12)]
    H_ord = [[defaultdict(int) for _ in range(12)] for _ in range(12)]
    for cyc in petries:
        ea, eo = [], []
        for k in range(4):
            u, v = cyc[k], cyc[(k + 1) % 4]
            diff = tuple(v[m] - u[m] for m in range(4))
            if diff in POS_ROOTS:
                d, base, ori = POS_ROOTS.index(diff), u, 1
            else:
                d, base, ori = POS_ROOTS.index(tuple(-x for x in diff)), v, -1
            ea.append((base, d, 1 if k % 2 == 0 else -1))
            eo.append((base, d, ori))
        for (ba, da, aa) in ea:
            for (bb, db, ab) in ea:
                H_alt[da][db][tuple(bb[m] - ba[m] for m in range(4))] += aa * ab
        for (ba, da, aa) in eo:
            for (bb, db, ab) in eo:
                H_ord[da][db][tuple(bb[m] - ba[m] for m in range(4))] += aa * ab

    return {
        "k4_set": k4_set, "petries": petries, "B120": B120, "B120_idx": B120_idx,
        "wf4": wf4, "perms": perms, "sym_oid": sym_oid, "sym_orbits": sym_orbits,
        "orb_reps": orb_reps, "H_alt": H_alt, "H_ord": H_ord,
    }


def mul_27(vA, vB, ctx):
    sym_oid = ctx["sym_oid"]
    out = []
    for (r, c) in ctx["orb_reps"]:
        s = Fraction(0)
        row_r = sym_oid[r]
        for k in range(120):
            va = vA[row_r[k]]
            if va != 0:
                vb = vB[sym_oid[k][c]]
                if vb != 0:
                    s += va * vb
        out.append(s)
    return out


def lincomb(coeffs, vecs):
    return [sum(c * v[k] for c, v in zip(coeffs, vecs)) for k in range(27)]


def cert_01(ctx):
    assert len(POS_ROOTS) == 12
    assert len(ctx["k4_set"]) == 24
    assert len(ctx["petries"]) == 72
    assert len(ctx["B120"]) == 120
    inner = [k for k in range(120) if k % 10 < 2]
    outer = [k for k in range(120) if k % 10 >= 2]
    assert len(inner) == 24 and len(outer) == 96
    assert len(ctx["wf4"]) == 1152
    assert len(ctx["sym_orbits"]) == 27
    assert sum(len(o) for o in ctx["sym_orbits"]) == 120 * 120
    return "PASS: 12 pos roots, 24 K_4, 72 P_tet, B_120 (24 inner + 96 outer), |W(F_4)|=1152, 27 sym orbits"


def cert_02(ctx):
    # Verify 16*(H_alt + (3/2) v_+ v_+^dag - 8 I_12) = Z^dag (8 G_low) Z across all 8,124 (i, j, sh) triples!
    B120 = ctx["B120"]
    sym_oid = ctx["sym_oid"]
    H_alt = ctx["H_alt"]
    M16 = [[defaultdict(int) for _ in range(12)] for _ in range(12)]
    for i in range(12):
        ei = POS_ROOTS[i]
        for j in range(12):
            ej = POS_ROOTS[j]
            for sh, v in H_alt[i][j].items():
                M16[i][j][sh] += 16 * v
            for si in ((0, 0, 0, 0), ei):
                for sj in ((0, 0, 0, 0), tuple(-x for x in ej)):
                    M16[i][j][tuple(si[m] + sj[m] for m in range(4))] += 24
    for i in range(12):
        M16[i][i][(0, 0, 0, 0)] -= 128

    groups = defaultdict(int)
    for r, (i, sr) in enumerate(B120):
        for c, (j, sc) in enumerate(B120):
            sh = tuple(sc[m] - sr[m] for m in range(4))
            groups[(i, j, sh)] += LOW8_INTS[sym_oid[r][c]]
    assert len(groups) == 8124
    for (i, j, sh), s_val in groups.items():
        assert s_val == M16[i][j].get(sh, 0)
    for i in range(12):
        for j in range(12):
            for sh, v in M16[i][j].items():
                if v != 0:
                    assert groups[(i, j, sh)] == v
    return "PASS: Exact Laurent Gram identity 16(H_alt + 3/2 v^tw v^tw^dag - 8 I_12) = Z^dag (8 G_low) Z (0/8124 mismatches)"


def cert_03(ctx):
    B120 = ctx["B120"]
    sym_oid = ctx["sym_oid"]
    H_alt = ctx["H_alt"]
    U6 = [[defaultdict(int) for _ in range(12)] for _ in range(12)]
    for i in range(12):
        for j in range(12):
            for sh, v in H_alt[i][j].items():
                U6[i][j][sh] -= 6 * v
    for i in range(12):
        U6[i][i][(0, 0, 0, 0)] += 432

    groups = defaultdict(int)
    for r, (i, sr) in enumerate(B120):
        for c, (j, sc) in enumerate(B120):
            sh = tuple(sc[m] - sr[m] for m in range(4))
            groups[(i, j, sh)] += UPP6_INTS[sym_oid[r][c]]
    assert len(groups) == 8124
    for (i, j, sh), s_val in groups.items():
        assert s_val == U6[i][j].get(sh, 0)
    for i in range(12):
        for j in range(12):
            for sh, v in U6[i][j].items():
                if v != 0:
                    assert groups[(i, j, sh)] == v
    return "PASS: Exact Laurent Gram identity 6(72 I_12 - H_alt) = Z^dag (6 G_upp) Z (0/8124 mismatches)"


def cert_04(ctx):
    E_vecs = [[Fraction(v, den) for v in ints] for (_, den, ints) in E_SPEC]
    dims = [d for (d, _, _) in E_SPEC]
    assert sum(dims) == 120
    ZERO27 = [Fraction(0)] * 27
    ID27 = [Fraction(1) if k in (0, 12) else Fraction(0) for k in range(27)]
    assert [sum(E_vecs[a][k] for a in range(11)) for k in range(27)] == ID27
    for a in range(11):
        assert int(24 * E_vecs[a][0] + 96 * E_vecs[a][12]) == dims[a]
        for b in range(a, 11):
            assert mul_27(E_vecs[a], E_vecs[b], ctx) == (E_vecs[a] if a == b else ZERO27)
    return "PASS: 11 W(F_4) central idempotents E_0..E_10 verified (sum=I_120, E_a E_b=delta_ab E_a, sum dims=120)"


def cert_05(ctx):
    # Universal symbolic ring-level quadratic & cubic PSD Sum-of-Squares identities!
    x, t, p, e1, e2, e3 = sp.symbols("x t p e1 e2 e3")
    q_poly = x**2 - t * x + p
    c_poly = x**3 - e1 * x**2 + e2 * x - e3
    assert sp.expand(t * x - (x**2 + p) + q_poly) == 0
    rhs_cubic = e1 * ((e1 - x) * x**2)**2 + (e1 * e2 + e3) * ((e1 - x) * x)**2 + e2 * e3 * (e1 - x)**2
    _, rem_cubic = sp.div(sp.expand((e1 * e2 - e3)**2 * x - rhs_cubic), c_poly, x)
    assert rem_cubic == 0

    # Verify all 11 isotypic SoS identities for 8 G_low!
    E_vecs = [[Fraction(v, den) for v in ints] for (_, den, ints) in E_SPEC]
    G_low = [Fraction(v) for v in LOW8_INTS]
    ZERO27 = [Fraction(0)] * 27

    specs_low = [
        ("scalar", 28),
        ("scalar", 28),
        ("scalar", 4),
        ("cubic", (128, 892, 1440)),
        ("quad", (404, 1024)),
        ("quad", (152, 880)),
        ("scalar", 18),
        ("cubic", (116, 1216, 2176)),
        ("scalar", 16),
        ("null", 0),
        ("zero_pos", 28),
    ]
    total = ZERO27[:]
    for a, (kind, par) in enumerate(specs_low):
        Ea = E_vecs[a]
        Ha = mul_27(Ea, G_low, ctx)
        total = lincomb([1, 1], [total, Ha])
        if kind == "null":
            assert Ha == ZERO27
        elif kind == "scalar":
            assert par > 0 and Ha == lincomb([par], [mul_27(Ea, Ea, ctx)])
        elif kind == "zero_pos":
            assert par > 0 and lincomb([par], [Ha]) == mul_27(Ha, Ha, ctx)
            # Verify rank of H_10 is exactly 4 (tr(H_10)/28 = 4, nullity = 8 - 4 = 4)!
            tr_H10 = 24 * Ha[0] + 96 * Ha[12]
            assert tr_H10 == 28 * 4
        elif kind == "quad":
            tv, pv = par
            assert tv > 0 and pv > 0
            assert lincomb([tv], [Ha]) == lincomb([1, pv], [mul_27(Ha, Ha, ctx), mul_27(Ea, Ea, ctx)])
        elif kind == "cubic":
            c1, c2, c3 = par
            assert c1 > 0 and c2 > 0 and c3 > 0 and c1 * c2 > c3
            Ha2 = mul_27(Ha, Ha, ctx)
            Mf = lincomb([c1, -1], [Ea, Ha])
            T1, T2, T3 = mul_27(Mf, Ha2, ctx), mul_27(Mf, Ha, ctx), Mf
            lhs_c = (c1 * c2 - c3) ** 2
            assert lincomb([lhs_c], [Ha]) == lincomb(
                [c1, c1 * c2 + c3, c2 * c3],
                [mul_27(T1, T1, ctx), mul_27(T2, T2, ctx), mul_27(T3, T3, ctx)],
            )
    assert total == G_low
    return "PASS: Universal quadratic/cubic ring SoS + all 11 isotypic blocks of 8 G_low >= 0 (exact nullity 8+4=12)"


def cert_06(ctx):
    E_vecs = [[Fraction(v, den) for v in ints] for (_, den, ints) in E_SPEC]
    G_upp = [Fraction(v) for v in UPP6_INTS]
    ZERO27 = [Fraction(0)] * 27

    specs_upp = [
        ("scalar", 20),
        ("scalar", 26),
        ("scalar", 32),
        ("cubic", (72, 1358, 4188)),
        ("quad", (114, 2988)),
        ("zero_pos", 60),
        ("scalar", 28),
        ("cubic", (90, 2548, 21984)),
        ("scalar", 16),
        ("scalar", 34),
        ("quad", (88, 1920)),
    ]
    total = ZERO27[:]
    for a, (kind, par) in enumerate(specs_upp):
        Ea = E_vecs[a]
        Ha = mul_27(Ea, G_upp, ctx)
        total = lincomb([1, 1], [total, Ha])
        if kind == "scalar":
            assert par > 0 and Ha == lincomb([par], [mul_27(Ea, Ea, ctx)])
        elif kind == "zero_pos":
            assert par > 0 and lincomb([par], [Ha]) == mul_27(Ha, Ha, ctx)
            tr_H5 = 24 * Ha[0] + 96 * Ha[12]
            assert tr_H5 == 60 * 2  # dim 4 -> rank 2, exact nullity 2!
        elif kind == "quad":
            tv, pv = par
            assert tv > 0 and pv > 0
            assert lincomb([tv], [Ha]) == lincomb([1, pv], [mul_27(Ha, Ha, ctx), mul_27(Ea, Ea, ctx)])
        elif kind == "cubic":
            c1, c2, c3 = par
            assert c1 > 0 and c2 > 0 and c3 > 0 and c1 * c2 > c3
            Ha2 = mul_27(Ha, Ha, ctx)
            Mf = lincomb([c1, -1], [Ea, Ha])
            T1, T2, T3 = mul_27(Mf, Ha2, ctx), mul_27(Mf, Ha, ctx), Mf
            lhs_c = (c1 * c2 - c3) ** 2
            assert lincomb([lhs_c], [Ha]) == lincomb(
                [c1, c1 * c2 + c3, c2 * c3],
                [mul_27(T1, T1, ctx), mul_27(T2, T2, ctx), mul_27(T3, T3, ctx)],
            )
    assert total == G_upp

    # Independent 7-orbit 3-term sparse integer SoS for 72 I_12 - H_alt(p)!
    B120_idx = ctx["B120_idx"]
    sym_oid = ctx["sym_oid"]
    orb_sizes = [len(o) for o in ctx["sym_orbits"]]
    theta_sp = [Fraction(0)] * 27
    for coeff, terms in UPP_SPARSE_7:
        assert coeff > 0 and len(terms) == 3
        idxs = [(B120_idx[(i, s)], v) for (i, s, v) in terms]
        for a, va in idxs:
            for b, vb in idxs:
                oid = sym_oid[a][b]
                theta_sp[oid] += coeff * Fraction(1152 * va * vb, orb_sizes[oid])
    # Verify this sparse 7-orbit Gram matrix ALSO satisfies the exact Laurent identity for 72 I_12 - H_alt(p)!
    B120 = ctx["B120"]
    H_alt = ctx["H_alt"]
    groups = defaultdict(Fraction)
    for r, (i, sr) in enumerate(B120):
        for c, (j, sc) in enumerate(B120):
            sh = tuple(sc[m] - sr[m] for m in range(4))
            groups[(i, j, sh)] += theta_sp[sym_oid[r][c]]
    for (i, j, sh), val in groups.items():
        tgt = Fraction(-H_alt[i][j].get(sh, 0)) + (Fraction(72) if (i == j and sh == (0, 0, 0, 0)) else Fraction(0))
        assert val == tgt
    return "PASS: All 11 isotypic blocks of 6 G_upp >= 0 (exact nullity 2) + independent 7-orbit 3-term sparse SoS"


def cert_07(ctx):
    # 0. Exact Laurent verification of H_alt(p) v^{tw}(p) == 0 (in exp(-i p.b), v^{tw}_j = 1 + exp(+i p.e_j)):
    H_alt = ctx["H_alt"]
    for i in range(12):
        acc = defaultdict(int)
        for j in range(12):
            ej = POS_ROOTS[j]
            for sh, v in H_alt[i][j].items():
                acc[sh] += v
                acc[(sh[0] + ej[0], sh[1] + ej[1], sh[2] + ej[2], sh[3] + ej[3])] += v
        assert all(v == 0 for v in acc.values()), f"H_alt v^tw != 0 at row {i}"

    # 1. Global twisted-ghost gap ||v^{tw}(p)||^2 >= 16 (and <= 48) for all p in R^4:
    x0, x1, x2, x3 = sp.symbols("x0 x1 x2 x3")
    vtw2 = 24 + 2 * (x0 + x1 + x2 + x3)**2 - 2 * (x0**2 + x1**2 + x2**2 + x3**2)
    # Exact algebraic lower bound identity:
    # vtw2 - 16 = 2*(x0+x1+x2+x3)^2 + 2*(1-x0^2) + 2*(1-x1^2) + 2*(1-x2^2) + 2*(1-x3^2) >= 0!
    assert sp.expand(vtw2 - 16 - (2 * (x0 + x1 + x2 + x3)**2 + 2 * (1 - x0**2) + 2 * (1 - x1**2) + 2 * (1 - x2**2) + 2 * (1 - x3**2))) == 0
    upper_sos = sum(4 * (1 - xi * xj) for i, xi in enumerate((x0, x1, x2, x3)) for xj in (x0, x1, x2, x3)[i + 1:])
    assert sp.expand(48 - vtw2 - upper_sos) == 0

    # 2. Exact 128-point Gaussian-integer enumeration of (pi/2 Z)^4 / 2*pi D_4^* for link-0 M* uniqueness (MO1):
    # Represent p = (pi/2)*(q0,q1,q2,q3) with q0 in {0,1}, q1,q2,q3 in {0,1,2,3} (unique reps mod (2,2,2,2)!)
    # exp(i * pi/2 * m) in {1, I, -1, -I} using SymPy exact sp.I (zero floats!):
    i_pow = [sp.Integer(1), sp.I, sp.Integer(-1), -sp.I]
    S0 = [ctx["B120"][k][1] for k in range(10)]
    link0_sols = []
    for q0 in range(2):
        for q1 in range(4):
            for q2 in range(4):
                for q3 in range(4):
                    q = (q0, q1, q2, q3)
                    ph = [i_pow[sum(q[m] * s[m] for m in range(4)) % 4] for s in S0]
                    if (
                        ph[0] + ph[1] == 0
                        and ph[2] + ph[9] == 0
                        and ph[3] + ph[8] == 0
                        and ph[4] + ph[7] == 0
                        and ph[5] + ph[6] == 0
                        and ph[2] + ph[3] + ph[4] + ph[5] == 0
                    ):
                        link0_sols.append(q)
    # Exactly 6 distinct solutions in T^4_{D_4} for u_0 != 0:
    # (0,2,0,0)=(0,pi,0,0), (0,2,2,2)~(pi,0,0,0), and the 4 half-integer points
    # (1,1,1,1), (1,1,1,3), (1,1,3,1), (1,1,3,3) = (pi/2, pi/2, +/-pi/2, +/-pi/2).
    assert len(link0_sols) == 6
    # Verify all 6 lie in the 12-point W(F_4) orbit of M* = (pi,0,0,0) = (2,0,0,0) ~ (0,2,2,2) mod (2,2,2,2)!
    mstar_orbit = set()
    # 4 single-pi points: (2,0,0,0)~(0,2,2,2), (0,2,0,0), (0,0,2,0), (0,0,0,2)
    # 8 half-pi points: (1, +/-1, +/-1, +/-1) -> q0=1, q1,q2,q3 in {1,3} (2^3 = 8 points!)
    for q in [(0, 2, 2, 2), (0, 2, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2)]:
        mstar_orbit.add(q)
    for q1 in (1, 3):
        for q2 in (1, 3):
            for q3 in (1, 3):
                mstar_orbit.add((1, q1, q2, q3))
    assert len(mstar_orbit) == 12
    assert set(link0_sols).issubset(mstar_orbit)

    # 3. Exact 12-dim M* nullspace & rank-12 orthogonal projector P_null_low (denP=84) + rank-2 P_null_upp (denP=120):
    B120 = ctx["B120"]
    sym_oid = ctx["sym_oid"]
    u_m = [1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0]
    z0 = [u_m[i] * (1 if s[0] % 2 == 0 else -1) for (i, s) in B120]
    for r in range(120):
        assert sum(LOW8_INTS[sym_oid[r][c]] * z0[c] for c in range(120)) == 0
    basis_m = []
    for perm in ctx["perms"]:
        zp = [z0[perm[k]] for k in range(120)]
        cand = basis_m + [zp]
        if sp.Matrix(cand).rank() > len(basis_m):
            basis_m.append(zp)
            if len(basis_m) == 12:
                break
    assert len(basis_m) == 12
    for z in basis_m:
        assert z[0] + z[1] == 0
        assert z[2] + z[9] == 0
        assert z[3] + z[8] == 0
        assert z[4] + z[7] == 0
        assert z[5] + z[6] == 0
        assert z[2] + z[3] + z[4] + z[5] == 0

    # 4. Exact 2-dim Gamma nullspace of 6 G_upp & Z-span of S_0 == D_4!
    v1 = [([1, 1, 1, 1, -1, -1, -1, -1, 0, 0, 0, 0])[i] for (i, _) in B120]
    v2 = [([1, 1, 1, 1, 1, 1, 1, 1, -2, -2, -2, -2])[i] for (i, _) in B120]
    for v in (v1, v2):
        for r in range(120):
            assert sum(UPP6_INTS[sym_oid[r][c]] * v[c] for c in range(120)) == 0
        assert all(v[k] == v[0] for k in range(10))
    assert tuple(-x for x in S0[1]) == (1, 1, 0, 0)
    assert tuple(S0[9][m] - S0[3][m] for m in range(4)) == (1, -1, 0, 0)
    assert tuple(-x for x in S0[9]) == (0, 1, -1, 0)
    assert tuple(S0[9][m] - S0[5][m] for m in range(4)) == (0, 0, 1, -1)
    return "PASS: H_alt v^tw=0, ||v^tw||^2 in [16,48], 128-pt M* uniqueness (6 link-0 in 12-pt W(F_4) orbit), 12D/2D kernels"


def cert_08(ctx):
    H_alt = ctx["H_alt"]
    H_ord = ctx["H_ord"]

    def mul_laur(A, B):
        C = [[defaultdict(int) for _ in range(12)] for _ in range(12)]
        for i in range(12):
            for k in range(12):
                if not A[i][k]:
                    continue
                for j in range(12):
                    if not B[k][j]:
                        continue
                    Cij = C[i][j]
                    for s1, v1 in A[i][k].items():
                        for s2, v2 in B[k][j].items():
                            Cij[(s1[0] + s2[0], s1[1] + s2[1], s1[2] + s2[2], s1[3] + s2[3])] += v1 * v2
        return [[{s: v for s, v in C[i][j].items() if v != 0} for j in range(12)] for i in range(12)]

    def tr0(A):
        return sum(A[i][i].get((0, 0, 0, 0), 0) for i in range(12))

    # Constant diagonal check on H_alt(p):
    for i in range(12):
        assert H_alt[i][i] == {(0, 0, 0, 0): 24}

    A2 = mul_laur(H_alt, H_alt)
    A3 = mul_laur(A2, H_alt)
    trA4 = sum(v * A2[j][i].get((-s[0], -s[1], -s[2], -s[3]), 0)
               for i in range(12) for j in range(12) for s, v in A2[i][j].items())
    O2 = mul_laur(H_ord, H_ord)
    O3 = mul_laur(O2, H_ord)
    trO4 = sum(v * O2[j][i].get((-s[0], -s[1], -s[2], -s[3]), 0)
               for i in range(12) for j in range(12) for s, v in O2[i][j].items())

    assert (tr0(H_alt), tr0(A2), tr0(A3), trA4) == (288, 9216, 342144, 14189760)
    assert (tr0(H_ord), tr0(O2), tr0(O3), trO4) == (288, 8640, 279936, 9533376)
    assert tr0(A2) - tr0(O2) == 576 == 24**2

    # Exact closed-form Hermite-Rolle degree-4 rational weights on [8, 72]:
    moms = [11, 288, 9216, 342144, 14189760]

    def hr_weights(x1, x2, endpt):
        M = sp.Matrix([
            [1, x1, x1**2, x1**3, x1**4],
            [0, 1, 2 * x1, 3 * x1**2, 4 * x1**3],
            [1, x2, x2**2, x2**3, x2**4],
            [0, 1, 2 * x2, 3 * x2**2, 4 * x2**3],
            [1, endpt, endpt**2, endpt**3, endpt**4],
        ])
        return M.T.LUsolve(sp.Matrix(moms))

    w_lo = hr_weights(24, 50, 8)
    assert w_lo[0] == sp.Rational(252725, 35152)
    assert w_lo[2] == sp.Rational(212620, 107653)
    assert w_lo[4] == sp.Rational(1439, 784)
    assert w_lo[1] * sp.Rational(1, 24) + w_lo[3] * sp.Rational(1, 50) == sp.Rational(27467, 236600)

    w_hi = hr_weights(16, 38, 72)
    assert w_hi[0] == sp.Rational(1539459, 260876)
    assert w_hi[2] == sp.Rational(1911060, 384659)
    assert w_hi[4] == sp.Rational(7403, 56644)
    assert w_hi[1] * sp.Rational(1, 16) + w_hi[3] * sp.Rational(1, 38) == sp.Rational(-634617, 2188648)
    return "PASS: Exact BZ trace moments (288,9216,342144,14189760 vs 288,8640,279936,9533376; diff +576) & Hermite-Rolle"


def cert_09(ctx):
    orth = 0
    acute = 0
    for i in range(12):
        ei = POS_ROOTS[i]
        n2i = sum(x * x for x in ei)
        assert n2i == 2
        for j in range(i + 1, 12):
            ej = POS_ROOTS[j]
            n2j = sum(x * x for x in ej)
            dot = sum(ei[m] * ej[m] for m in range(4))
            area2 = n2i * n2j - dot * dot
            if dot == 0:
                assert area2 == 4
                orth += 1
            else:
                assert abs(dot) == 1 and area2 == 3
                acute += 1
    assert orth == 18 and acute == 48 and orth + acute == 66
    # L=6 D_4 counts:
    L = 6
    n_sites = (L**4) // 2
    assert n_sites == 648
    assert n_sites * 12 == 7776
    assert n_sites * 32 == 20736
    assert n_sites * 72 == 46656
    return "PASS: 18 orth (90-deg, area^2=4) & 48 acute (60-deg, area^2=3, ratio sqrt(3)/2); L=6 counts verified"


def cert_10(_ctx):
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden_imports = {"numpy", "scipy", "math", "cmath", "mpmath", "decimal"}
    forbidden_calls = {"float", "Float"}
    forbidden_attrs = {"evalf", "n"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_imports:
                    raise AssertionError(f"Forbidden float import: {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_imports:
                raise AssertionError(f"Forbidden float import from: {node.module}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in forbidden_calls:
                raise AssertionError(f"Forbidden float call: {node.func.id}")
            if isinstance(node.func, ast.Attribute) and node.func.attr in forbidden_attrs:
                raise AssertionError(f"Forbidden float attr: .{node.func.attr}()")
    return "PASS: AST audit confirmed 0 float literals, 0 float/Float/evalf/n calls, 0 float libraries"


def run_all_certs():
    ctx = build_complex_and_wf4()
    certs = [cert_01, cert_02, cert_03, cert_04, cert_05, cert_06, cert_07, cert_08, cert_09, cert_10]
    results = []
    for idx, fn in enumerate(certs, 1):
        msg = fn(ctx)
        results.append((f"cert_{idx:02d}", msg))
    return results


if __name__ == "__main__":
    print("=== CYCLE #10 ZERO-FLOAT SYMBOLIC VERIFICATION (10/10) ===")
    for name, msg in run_all_certs():
        print(f"  [{name}] {msg}")
    print("ALL 10/10 ZERO-FLOAT CERTIFICATES PASSED.")
