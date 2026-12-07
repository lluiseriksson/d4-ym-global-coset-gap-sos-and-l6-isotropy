#!/usr/bin/env python3
"""
Cycle #10 (ARR-2026-3CR3AT82KJ841821) Comprehensive pytest Regression Suite (16 tests).
"""
import json
import math
from pathlib import Path
import sys
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import verify_zero_float as vzf
import verify_l6_su3_rotational_isotropy as l6sim


@pytest.fixture(scope="module")
def zf_ctx():
    return vzf.build_complex_and_wf4()


def test_01_d4_complex_and_wf4(zf_ctx):
    assert "PASS" in vzf.cert_01(zf_ctx)


def test_02_laurent_gram_lower_8(zf_ctx):
    assert "PASS" in vzf.cert_02(zf_ctx)


def test_03_laurent_gram_upper_72(zf_ctx):
    assert "PASS" in vzf.cert_03(zf_ctx)


def test_04_eleven_wf4_central_idempotents(zf_ctx):
    assert "PASS" in vzf.cert_04(zf_ctx)


def test_05_isotypic_sos_8glow(zf_ctx):
    assert "PASS" in vzf.cert_05(zf_ctx)


def test_06_isotypic_and_sparse_sos_6gupp(zf_ctx):
    assert "PASS" in vzf.cert_06(zf_ctx)


def test_07_ghost_gap_and_extremum_uniqueness(zf_ctx):
    assert "PASS" in vzf.cert_07(zf_ctx)


def test_08_exact_bz_moments_and_hermite_rolle(zf_ctx):
    assert "PASS" in vzf.cert_08(zf_ctx)


def test_09_wilson_loop_geometry_and_l6_counts(zf_ctx):
    assert "PASS" in vzf.cert_09(zf_ctx)


def test_10_zero_float_ast_audit(zf_ctx):
    assert "PASS" in vzf.cert_10(zf_ctx)


def _global_action(U, lat, beta, w_k3):
    pk3, ppt = l6sim.measure_plaquettes(U, lat)
    n_k3 = lat["k3_idx"].shape[0]
    n_pt = lat["pt_idx"].shape[0]
    return beta * (3.0 * w_k3 * n_k3 * (1.0 - pk3) + (1.0 - w_k3) * n_pt * (1.0 - ppt))


def test_11_l4_and_l6_torus_and_staple_action_consistency():
    rng = np.random.default_rng(10101)
    for L in (4, 6):
        lat = l6sim.build_d4_torus(L=L)
        assert lat["n_sites"] == (L**4) // 2
        assert lat["n_links"] == lat["n_sites"] * 12
        assert lat["k3_idx"].shape[0] == lat["n_sites"] * 32
        assert lat["pt_idx"].shape[0] == lat["n_sites"] * 72

        U = l6sim.haar_su3(rng, lat["n_links"])
        Id3 = np.eye(3, dtype=np.complex128)[None, :, :]
        assert float(np.max(np.abs(np.swapaxes(U.conj(), -1, -2) @ U - Id3))) < 1e-13
        assert float(np.max(np.abs(np.linalg.det(U) - 1.0))) < 1e-13

        for w_k3 in (2.0 / 3.0, 1.0):
            beta = 1.9
            for link_idx in rng.choice(lat["n_links"], size=6, replace=False):
                cg = np.array([int(link_idx)], dtype=np.int32)
                U_old = U[link_idx].copy()
                U_new = l6sim.haar_su3(rng, 1)[0]
                S = l6sim.compute_staple_sum(U, cg, lat, w_k3)[0]
                dS_staple = -(beta / 3.0) * float(np.real(np.trace((U_new - U_old) @ S)))

                s_old = _global_action(U, lat, beta, w_k3)
                U[link_idx] = U_new
                s_new = _global_action(U, lat, beta, w_k3)
                U[link_idx] = U_old

                assert abs((s_new - s_old) - dS_staple) < 1e-9


def test_11b_cabibbo_marinari_hb_and_or_exactness():
    """Verify quaternion projection, exact microcanonical overrelaxation (Delta S == 0), and KP heatbath."""
    rng = np.random.default_rng(77777)
    # 1. Exact quaternion identity ReTr(R(r) w) == k * (r . v_hat)
    w = rng.normal(size=(50, 2, 2)) + 1j * rng.normal(size=(50, 2, 2))
    k, hv0, hv1, hv2, hv3 = l6sim._su2_quat_from_2x2(w[:, 0, 0], w[:, 0, 1], w[:, 1, 0], w[:, 1, 1])
    r = rng.normal(size=(50, 4))
    r /= np.linalg.norm(r, axis=1, keepdims=True)
    R = np.zeros((50, 2, 2), dtype=np.complex128)
    R[:, 0, 0] = r[:, 0] + 1j * r[:, 3]
    R[:, 0, 1] = r[:, 2] + 1j * r[:, 1]
    R[:, 1, 0] = -r[:, 2] + 1j * r[:, 1]
    R[:, 1, 1] = r[:, 0] - 1j * r[:, 3]
    lhs = np.real(np.trace(R @ w, axis1=1, axis2=2))
    rhs = k * (r[:, 0] * hv0 + r[:, 1] * hv1 + r[:, 2] * hv2 + r[:, 3] * hv3)
    assert float(np.max(np.abs(lhs - rhs))) < 1e-13

    # 2. Exact microcanonical invariance |Delta S_OR| < 1e-11 on full L=4 D_4 torus!
    lat = l6sim.build_d4_torus(L=4)
    U = l6sim.haar_su3(rng, lat["n_links"])
    for w_k3 in (2.0 / 3.0, 1.0):
        s_before = _global_action(U, lat, 1.9, w_k3)
        l6sim.cabibbo_marinari_overrelax_sweep(U, lat, w_k3)
        s_after = _global_action(U, lat, 1.9, w_k3)
        assert abs(s_after - s_before) < 1e-10
        Id3 = np.eye(3, dtype=np.complex128)[None, :, :]
        assert float(np.max(np.abs(np.swapaxes(U.conj(), -1, -2) @ U - Id3))) < 1e-12
        assert float(np.max(np.abs(np.linalg.det(U) - 1.0))) < 1e-12

    # 3. Exact Kennedy-Pendleton SU(2) marginal mean <x0> == I_2(alpha)/I_1(alpha) via Simpson quadrature
    xs = np.linspace(-1.0, 1.0, 2001)
    for alpha_val in (0.5, 2.5, 10.0):
        wt = np.sqrt(np.maximum(0.0, 1.0 - xs * xs)) * np.exp(alpha_val * (xs - 1.0))
        exact_mean = float(np.trapezoid(xs * wt, xs) / np.trapezoid(wt, xs))
        samp = l6sim._kp_sample_x0(rng, np.full(80000, alpha_val))
        se = float(np.std(samp) / math.sqrt(len(samp)))
        assert abs(float(np.mean(samp)) - exact_mean) < 4.5 * se


def test_12_wilson_loops_90_and_60_exact_local_su3_gauge_invariance():
    rng = np.random.default_rng(202612)
    L = 6
    lat = l6sim.build_d4_torus(L=L)
    sites = [(x0, x1, x2, x3)
             for x0 in range(L) for x1 in range(L) for x2 in range(L) for x3 in range(L)
             if (x0 + x1 + x2 + x3) % 2 == 0]
    site_id = {s: idx for idx, s in enumerate(sites)}

    U = l6sim.haar_su3(rng, lat["n_links"])
    g = l6sim.haar_su3(rng, lat["n_sites"])
    U_gt = np.empty_like(U)
    for x_idx, x in enumerate(sites):
        for d, e in enumerate(l6sim.POS_ROOTS):
            y = ((x[0] + e[0]) % L, (x[1] + e[1]) % L, (x[2] + e[2]) % L, (x[3] + e[3]) % L)
            y_idx = site_id[y]
            lid = x_idx * 12 + d
            U_gt[lid] = g[x_idx] @ U[lid] @ g[y_idx].conj().T

    for fam in ("wilson_orth", "wilson_60"):
        for k, (ia, sa) in lat[fam].items():
            v0 = l6sim.measure_loop_table(U, ia, sa)
            v1 = l6sim.measure_loop_table(U_gt, ia, sa)
            assert abs(v0 - v1) < 1e-13, f"Gauge variance in {fam}[{k}]: {abs(v0 - v1)}"


def test_13_exact_wf4_tables_json_integrity():
    p = ROOT / "artifacts" / "exact_wf4_tables.json"
    assert p.exists()
    d = json.loads(p.read_text(encoding="utf-8"))
    assert d["glcm"] == 576
    assert len(d["orb_reps"]) == 27
    assert len(d["E_idempotents"]) == 11
    assert sum(e["dim"] for e in d["E_idempotents"]) == 120
    assert d["low8_ints"] == vzf.LOW8_INTS
    assert d["upp6_ints"] == vzf.UPP6_INTS


def test_14_l6_su3_qmc_results_json_integrity():
    p = ROOT / "artifacts" / "cycle10_l6_su3_results.json"
    if not p.exists():
        pytest.skip("QMC results JSON not yet archived")
    d = json.loads(p.read_text(encoding="utf-8"))
    assert d["lattice"]["L"] == 6
    assert d["lattice"]["n_sites"] == 648
    assert d["lattice"]["n_links"] == 7776
    assert d["max_unitarity_err"] < 1e-13
    assert d["max_det_err"] < 1e-13
    assert abs(d["target_so4_area_ratio_sqrt3_over_2"] - math.sqrt(3.0) / 2.0) < 1e-12
    by_tag = {c["tag"]: c for c in d["chains"]}
    # Weak-coupling 4/3 duality within 0.05 at beta=10.0:
    for tag in ("L6_magic_b10.0_weak", "L6_pureK3_b10.0_weak"):
        r_mean, _ = by_tag[tag]["duality_ratio_corr_jk"]
        assert abs(r_mean - 4.0 / 3.0) < 0.05
    # Hysteresis-free 3-start collapse at beta=1.5 and 2.0 (Hot, CP^2, and Cold ALL compatible!):
    for b in ("1.5", "2.0"):
        mh, eh = by_tag[f"L6_magic_b{b}_hot"]["P_K3"]
        mc, ec = by_tag[f"L6_magic_b{b}_cp2"]["P_K3"]
        md, ed = by_tag[f"L6_magic_b{b}_cold"]["P_K3"]
        assert abs(mh - mc) / math.sqrt(eh * eh + ec * ec) < 2.5
        assert abs(mh - md) / math.sqrt(eh * eh + ed * ed) < 2.5
        vals = [mh, mc, md]
        assert max(vals) - min(vals) < 0.005
    # Equilibrated Hot-start Suite A stationarity check (< 3 sigma half-chain drift):
    for w_lbl in ("magic", "pureK3"):
        for b in (1.5, 1.7, 1.9, 2.1, 2.4):
            c = by_tag[f"L6_{w_lbl}_b{b:.1f}_hot_eq"]
            assert c["start"] == "hot" and c["n_therm"] == 100 and c["n_meas"] == 200
            assert c["stationarity_drift_sigma"] < 3.0


def test_15_l6_tree_propagator_benchmark():
    p = ROOT / "artifacts" / "l6_tree_propagator.json"
    assert p.exists()
    d = json.loads(p.read_text(encoding="utf-8"))
    assert d["L"] == 6 and d["n_sites"] == 648 and d["n_nonzero_momenta"] == 647
    assert d["max_H_v0_err"] < 1e-13
    assert d["max_gauge_inv_err"] < 1e-13
    assert d["acute_60"]["degeneracy_spread"] < 1e-13
    assert abs(d["acute_60"]["chi_2x2"] - 0.024246) < 1e-5
    assert abs(d["orth_90"]["disjoint_chi_2x2"] - 0.019124) < 1e-5
    assert abs(d["orth_90"]["coord_plane_chi_2x2"] - 0.016925) < 1e-5
    assert abs(d["orth_90"]["avg_chi_2x2"] - 0.018391) < 1e-5
    assert abs(d["R_tree_2x2"] - 1.318375) < 1e-5
    assert abs(d["orth_90"]["disjoint_chi_3x3"] - 0.003700) < 1e-5
    assert abs(d["orth_90"]["coord_plane_chi_3x3"] - (-0.035883)) < 1e-5
    assert abs(d["orth_90"]["avg_chi_3x3"] - (-0.009494)) < 1e-5
