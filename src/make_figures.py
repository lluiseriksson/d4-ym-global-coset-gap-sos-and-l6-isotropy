#!/usr/bin/env python3
"""
Generate all 3 publication-grade Type-42 vector PDF figures for Cycle #10
(ARR-2026-3CR3AT82KJ841821):
  figs/fig1_wf4_isotypic_sos_spectrum.pdf
  figs/fig2_l6_su3_wilson_and_isotropy.pdf
  figs/fig3_l6_phase_collapse_and_duality.pdf
"""
import json
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.8,
})

ROOT = Path(__file__).resolve().parent.parent
FIGS = ROOT / "figs"
FIGS.mkdir(exist_ok=True)


def make_fig1():
    """W(F_4) 11-isotypic SoS spectra of 8 G_low & 6 G_upp + degree-4 Hermite-Rolle envelope on [8, 72]."""
    # Exact eigenvalues of each isotypic block (from exact minimal polynomials):
    # 8 G_low:
    low_eigs = [
        (0, 4, [28.0]),
        (1, 6, [28.0]),
        (2, 12, [4.0]),
        (3, 24, sorted(np.roots([1, -128, 892, -1440]).real.tolist())),
        (4, 2, sorted(np.roots([1, -404, 1024]).real.tolist())),
        (5, 4, sorted(np.roots([1, -152, 880]).real.tolist())),
        (6, 16, [18.0]),
        (7, 27, sorted(np.roots([1, -116, 1216, -2176]).real.tolist())),
        (8, 9, [16.0]),
        (9, 8, [0.0]),
        (10, 8, [0.0, 28.0]),
    ]
    upp_eigs = [
        (0, 4, [20.0]),
        (1, 6, [26.0]),
        (2, 12, [32.0]),
        (3, 24, sorted(np.roots([1, -72, 1358, -4188]).real.tolist())),
        (4, 2, sorted(np.roots([1, -114, 2988]).real.tolist())),
        (5, 4, [0.0, 60.0]),
        (6, 16, [28.0]),
        (7, 27, sorted(np.roots([1, -90, 2548, -21984]).real.tolist())),
        (8, 9, [16.0]),
        (9, 8, [34.0]),
        (10, 8, sorted(np.roots([1, -88, 1920]).real.tolist())),
    ]

    fig, axes = plt.subplots(1, 2, figsize=(10.4, 4.1), constrained_layout=True)

    # Panel (a): 11-isotypic SoS eigenvalue spectra
    ax = axes[0]
    for idx, dim, evs in low_eigs:
        for ev in evs:
            col = "#c0392b" if ev == 0.0 else "#1f5a99"
            mk = "D" if ev == 0.0 else "o"
            ax.scatter(idx - 0.14, max(ev, 0.15) if ev == 0.0 else ev,
                       color=col, marker=mk, s=36 if ev == 0.0 else 28, zorder=4)
    for idx, dim, evs in upp_eigs:
        for ev in evs:
            col = "#d35400" if ev == 0.0 else "#1e8449"
            mk = "s" if ev == 0.0 else "^"
            ax.scatter(idx + 0.14, max(ev, 0.15) if ev == 0.0 else ev,
                       color=col, marker=mk, s=36 if ev == 0.0 else 28, zorder=4)
    # Legend proxies
    ax.scatter([], [], color="#1f5a99", marker="o", s=28, label=r"$8G_{\mathrm{low}}$ positive ($\mathrm{rk}=108$)")
    ax.scatter([], [], color="#c0392b", marker="D", s=34, label=r"$8G_{\mathrm{low}}$ exact $M^*$ null (dim $8{+}4=12$)")
    ax.scatter([], [], color="#1e8449", marker="^", s=28, label=r"$6G_{\mathrm{upp}}$ positive ($\mathrm{rk}=118$)")
    ax.scatter([], [], color="#d35400", marker="s", s=34, label=r"$6G_{\mathrm{upp}}$ exact $\Gamma$ null (dim $2$)")
    ax.axhline(0.15, color="#888888", ls="--", lw=0.7)
    ax.set_yscale("log")
    ax.set_ylim(0.1, 700)
    ax.set_xticks(range(11))
    ax.set_xticklabels([f"$E_{{{i}}}$\n({d})" for i, d, _ in low_eigs], fontsize=7.5)
    ax.set_xlabel(r"$W(F_4)$ Central Idempotent $E_a$ (dimension)")
    ax.set_ylabel(r"Eigenvalue (zeros plotted at $0.15$)")
    ax.set_title(r"(a) Exact $W(F_4)$ 11-Isotypic SoS Spectra")
    ax.grid(True, which="major", alpha=0.25)
    ax.legend(loc="upper right", framealpha=0.92)

    # Panel (b): Degree-4 Hermite-Rolle polynomial envelope of ln(lambda) on [8, 72]
    ax = axes[1]
    lam = np.linspace(8.0, 72.0, 400)
    y_exact = np.log(lam)

    def hermite_poly(x1, x2, ep):
        M = np.array([
            [1, x1, x1**2, x1**3, x1**4],
            [0, 1, 2*x1, 3*x1**2, 4*x1**3],
            [1, x2, x2**2, x2**3, x2**4],
            [0, 1, 2*x2, 3*x2**2, 4*x2**3],
            [1, ep, ep**2, ep**3, ep**4],
        ], dtype=float)
        rhs = np.array([math.log(x1), 1.0/x1, math.log(x2), 1.0/x2, math.log(ep)], dtype=float)
        return np.linalg.solve(M, rhs)

    c_lo = hermite_poly(24.0, 50.0, 8.0)
    c_hi = hermite_poly(16.0, 38.0, 72.0)
    p_lo = sum(c_lo[k] * lam**k for k in range(5))
    p_hi = sum(c_hi[k] * lam**k for k in range(5))

    ax.plot(lam, y_exact - p_lo, color="#1f5a99", lw=1.8, label=r"$\ln\lambda - P_{\mathrm{lo}}(\lambda) \geq 0$ (nodes $8, 24^2, 50^2$)")
    ax.plot(lam, p_hi - y_exact, color="#c0392b", lw=1.8, ls="--", label=r"$P_{\mathrm{hi}}(\lambda) - \ln\lambda \geq 0$ (nodes $16^2, 38^2, 72$)")
    ax.fill_between(lam, 0, y_exact - p_lo, color="#1f5a99", alpha=0.10)
    ax.fill_between(lam, 0, p_hi - y_exact, color="#c0392b", alpha=0.08)
    ax.scatter([8, 24, 50], [0, 0, 0], color="#1f5a99", s=34, zorder=5)
    ax.scatter([16, 38, 72], [0, 0, 0], color="#c0392b", marker="s", s=34, zorder=5)
    ax.set_xlim(6, 74)
    ax.set_ylim(-0.004, 0.085)
    ax.set_xlabel(r"Physical coset eigenvalue $\lambda \in [8, 72]$")
    ax.set_ylabel(r"Nonnegative Hermite--Rolle slack")
    ax.set_title(r"(b) Exact Degree-4 Hermite--Rolle Envelope on $[8,72]$")
    ax.text(
        0.52, 0.62,
        "Zero-quadrature analytic bounds:\n"
        r"$34.50785 \leq \langle\ln\det' H_{\mathrm{alt}}\rangle_{\mathrm{BZ}} \leq 34.70256$" + "\n"
        r"Exact BZ value: $34.62582$ (width $0.56\%$)",
        transform=ax.transAxes, fontsize=8.0,
        bbox=dict(boxstyle="round,pad=0.35", fc="#f8f9fa", ec="#bbbbbb"),
    )
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper left", framealpha=0.92)

    out = FIGS / "fig1_wf4_isotypic_sos_spectrum.pdf"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")


def make_fig2_and_3(qmc_path):
    d = json.loads(qmc_path.read_text(encoding="utf-8"))
    tree_path = ROOT / "artifacts" / "l6_tree_propagator.json"
    tree_d = json.loads(tree_path.read_text(encoding="utf-8"))
    r_tree_22 = float(tree_d["R_tree_2x2"])
    by_tag = {c["tag"]: c for c in d["chains"]}
    so4_ratio = d["target_so4_area_ratio_sqrt3_over_2"]

    betas = [1.5, 1.7, 1.9, 2.1, 2.4]

    # --- Figure 2: L=6 Creutz ratios & direct rotational-isotropy ratio R_iso(2,2) (equilibrated Hot starts!) ---
    fig, axes = plt.subplots(1, 2, figsize=(10.4, 4.1), constrained_layout=True)

    ax = axes[0]
    for w_lbl, col, mk, lab in [
        ("magic", "#1f5a99", "o", r"Magic Cure II ($w^*=2/3$)"),
        ("pureK3", "#c0392b", "s", r"Pure $K_3$ ($w=1$)"),
    ]:
        co = [by_tag[f"L6_{w_lbl}_b{b:.1f}_hot_eq"]["chi_orth_22"][0] for b in betas]
        coe = [by_tag[f"L6_{w_lbl}_b{b:.1f}_hot_eq"]["chi_orth_22"][1] for b in betas]
        c6 = [by_tag[f"L6_{w_lbl}_b{b:.1f}_hot_eq"]["chi_60_22"][0] for b in betas]
        c6e = [by_tag[f"L6_{w_lbl}_b{b:.1f}_hot_eq"]["chi_60_22"][1] for b in betas]
        ax.errorbar(betas, co, yerr=coe, color=col, marker=mk, lw=1.6, capsize=3,
                    label=lab + r" $\chi_\perp(2,2)$")
        ax.errorbar(betas, c6, yerr=c6e, color=col, marker=mk, mfc="white", ls="--", lw=1.4, capsize=3,
                    label=lab + r" $\chi_{60^\circ}(2,2)$")
    ax.set_xlabel(r"Coupling $\beta$ on $L=6$ $D_4$ ($648$ sites, $7{,}776$ $\mathrm{SU}(3)$ links)")
    ax.set_ylabel(r"Correlated-jackknife Creutz ratio $\chi(2,2)$")
    ax.set_title(r"(a) Equilibrated $L=6$ $\mathrm{SU}(3)$ Creutz Ratios ($90^\circ$ vs $60^\circ$)")
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper right", framealpha=0.92, fontsize=7.6)

    ax = axes[1]
    for w_lbl, col, mk, dx, lab in [
        ("magic", "#1f5a99", "o", -0.015, r"Magic Cure II ($w^*=2/3$, $O(a^4 F^4)$ isotropic)"),
        ("pureK3", "#c0392b", "s", +0.015, r"Pure $K_3$ ($w=1$)"),
    ]:
        rm = [by_tag[f"L6_{w_lbl}_b{b:.1f}_hot_eq"]["R_iso_22_corr_jk"][0] for b in betas]
        re = [by_tag[f"L6_{w_lbl}_b{b:.1f}_hot_eq"]["R_iso_22_corr_jk"][1] for b in betas]
        ax.errorbar([b + dx for b in betas], rm, yerr=re, color=col, marker=mk, lw=1.7, capsize=3.5, label=lab)
    ax.axhline(r_tree_22, color="#8e44ad", ls="-.", lw=1.5,
               label=rf"Exact $L=6$ $D_4$ 1-gluon tree ratio $R_{{\mathrm{{tree}}}}(2,2) = {r_tree_22:.4f}$")
    ax.axhline(so4_ratio, color="#1e8449", ls="--", lw=1.5,
               label=r"Pure confining area-law limit $\sqrt{3}/2 \approx 0.8660$")
    ax.set_ylim(0.80, 1.56)
    ax.set_xlabel(r"Coupling $\beta$ on $L=6$ $D_4$")
    ax.set_ylabel(r"$R_{\mathrm{iso}}(2,2) = \chi_{60^\circ}(2,2) / \chi_\perp(2,2)$")
    ax.set_title(r"(b) Direct $L=6$ Rotational-Isotropy Ratio $R_{\mathrm{iso}}(2,2)$")
    ax.grid(True, alpha=0.25)
    ax.legend(loc="lower left", framealpha=0.92, fontsize=7.4)

    out2 = FIGS / "fig2_l6_su3_wilson_and_isotropy.pdf"
    fig.savefig(out2, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out2}")

    # --- Figure 3: L=6 Hysteresis-Free Single-Phase Collapse + Weak-Coupling 4/3 Duality + BZ Moments ---
    fig, axes = plt.subplots(1, 2, figsize=(10.4, 4.1), constrained_layout=True)

    ax = axes[0]
    starts = ["cold", "hot", "cp2"]
    s_labels = [r"Cold ($I_3$)", "Hot (Haar)", r"$\mathbb{C}\mathrm{P}^2$ ($J_3$)"]
    colors = ["#1f5a99", "#c0392b", "#8e44ad"]
    x_pos = np.arange(2)
    width = 0.22
    for si, (st, slab, col) in enumerate(zip(starts, s_labels, colors)):
        vals = [by_tag[f"L6_magic_b{b}_{st}"]["P_K3"][0] for b in ("1.5", "2.0")]
        errs = [by_tag[f"L6_magic_b{b}_{st}"]["P_K3"][1] for b in ("1.5", "2.0")]
        ax.bar(x_pos + (si - 1) * width, vals, width=width * 0.9, yerr=errs, color=col, alpha=0.85,
               capsize=3, label=slab)
    ax.set_xticks(x_pos)
    ax.set_xticklabels([r"$\beta = 1.5$ ($L=6$, $w^*=2/3$)", r"$\beta = 2.0$ ($L=6$, $w^*=2/3$)"])
    ax.set_ylabel(r"Mean $K_3$ plaquette $\langle P_{K_3} \rangle$")
    ax.set_title(r"(a) $L=6$ Hysteresis-Free Single-Phase Collapse")
    ax.set_ylim(0.0, 0.84)
    ax.grid(True, axis="y", alpha=0.25)
    ax.legend(loc="upper left", framealpha=0.92)

    ax = axes[1]
    # Panel (b): Weak-coupling 4/3 duality at beta=10.0 on L=6 + exact BZ moment ratio H_alt/H_ord
    r_mag = by_tag["L6_magic_b10.0_weak"]["duality_ratio_corr_jk"]
    r_k3 = by_tag["L6_pureK3_b10.0_weak"]["duality_ratio_corr_jk"]
    ks = [1, 2, 3, 4]
    h_alt_m = [288, 9216, 342144, 14189760]
    h_ord_m = [288, 8640, 279936, 9533376]
    ratios = [a / o for a, o in zip(h_alt_m, h_ord_m)]

    ax.plot(ks, ratios, marker="o", color="#1f5a99", lw=1.8, ms=6,
            label=r"Exact BZ moment ratio $\langle\mathrm{Tr}\,H_{\mathrm{alt}}^k\rangle / \langle\mathrm{Tr}\,H_{\mathrm{ord}}^k\rangle$")
    ax.axhline(1.0, color="#888888", ls=":", lw=1.0)
    ax.axhline(4.0 / 3.0, color="#1e8449", ls="--", lw=1.3, label=r"Exact tree/1-loop duality ratio $4/3 = 1.3333$")
    ax.errorbar([2.85], [r_mag[0]], yerr=[r_mag[1]], fmt="D", color="#d35400", capsize=4, ms=6.5,
                label=rf"$L=6$ $\beta=10$ magic $u_{{P_{{\mathrm{{tet}}}}}}/u_{{K_3}} = {r_mag[0]:.4f} \pm {r_mag[1]:.4f}$")
    ax.errorbar([3.15], [r_k3[0]], yerr=[r_k3[1]], fmt="s", color="#8e44ad", capsize=4, ms=6.0,
                label=rf"$L=6$ $\beta=10$ pure $K_3$ $u_{{P_{{\mathrm{{tet}}}}}}/u_{{K_3}} = {r_k3[0]:.4f} \pm {r_k3[1]:.4f}$")
    ax.set_xticks(ks)
    ax.set_xticklabels([r"$k=1$" + "\n(mean)", r"$k=2$" + "\n($+576$)", r"$k=3$", r"$k=4$"])
    ax.set_ylabel("Dimensionless ratio")
    ax.set_title(r"(b) CW Variance Surplus ($+576$) & $L=6$ $4/3$ Duality")
    ax.set_ylim(0.95, 1.58)
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper left", framealpha=0.92, fontsize=7.5)

    out3 = FIGS / "fig3_l6_phase_collapse_and_duality.pdf"
    fig.savefig(out3, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out3}")


if __name__ == "__main__":
    make_fig1()
    qmc_path = ROOT / "artifacts" / "cycle10_l6_su3_results.json"
    if qmc_path.exists():
        make_fig2_and_3(qmc_path)
    else:
        print("QMC results JSON not yet present; only fig1 generated.")
