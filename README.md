# Global 4D $D_4$ Coset Spectral Enclosure $[8,72]$, Exact $W(F_4)$ 11-Isotypic Positivstellensatz, Hermite–Rolle Log-Determinant Bounds, and Large-Volume $L=6$ $\mathrm{SU}(3)$ QMC

**AIRR.SCIENCE Sovereign Record:** `ARR-2026-3CR3AT82KJ841821`  
**Author:** Lluis Eriksson  
**License:** MIT

## Highlights

1. **Global 4D Brillouin-Zone Coset Spectral Enclosure $\operatorname{spec}_{\mathrm{phys}}(H_{\mathrm{alt}}(p)) \subset [8, 72]$ ($\forall p \in \mathbb{R}^4$) & Extremum Rigidity:**
   - Built on the $W(F_4)$-invariant $120$-dimensional midpoint-centered link-star Laurent module $B_{120}$ ($24$ inner + $96$ outer shifts), decomposing into $27$ symmetric ($36$ directed) $W(F_4)$-orbits and $11$ exact rational central idempotents $E_0,\dots,E_{10}$ (global LCM $576$, dims $4+6+12+24+2+4+16+27+9+8+8 = 120$).
   - Exact Laurent Gram representations across all $8{,}124$ $(i,j,\text{shift})$ triples ($0$ mismatches):
     - $16\bigl(H_{\mathrm{alt}}(p) + \frac{3}{2}v^{\mathrm{tw}}(p)v^{\mathrm{tw}}(p)^\dagger - 8 I_{12}\bigr) = Z(p)^\dagger (8 G_{\mathrm{low}}) Z(p)$ (rank $108$, exact nullity $8+4=12$, forcing the exact $12$-point $W(F_4)\cdot M^*$ minimum orbit).
     - $6\bigl(72 I_{12} - H_{\mathrm{alt}}(p)\bigr) = Z(p)^\dagger (6 G_{\mathrm{upp}}) Z(p)$ (rank $118$, exact nullity $2$, forcing unique $\Gamma = (0,0,0,0) \bmod 2\pi D_4^*$; also independently certified by a $7$-orbit $3$-term sparse integer SoS for $600(72 I_{12} - H_{\mathrm{alt}})$).
   - Universal full-$120\times 120$ positive semidefiniteness, all $22$ exact isotypic projections & minimal polynomials, and universal Moore–Penrose reverse-nullity kernel characterizations proved in standalone Lean `4.36.0` (`3,026` lines, `-DwarningAsError=true`, `14/14` theorems, zero imports, zero `sorry`, zero `native_decide`, core axioms `[propext, Classical.choice, Quot.sound]` only; SHA-256 `9752ae1892adad71804ee6a21cdc8e781d3ed2c38019d1a8f6172a7c867b9020`).

2. **Exact BZ Trace Moments, Coleman–Weinberg Variance Surplus ($+576 = 24^2$), & Zero-Quadrature Hermite–Rolle Bounds:**
   - $\langle\mathrm{Tr}\,H_{\mathrm{alt}}^k\rangle_{\mathrm{BZ}} = (288, 9216, 342144, 14189760)$ vs $\langle\mathrm{Tr}\,H_{\mathrm{ord}}^k\rangle_{\mathrm{BZ}} = (288, 8640, 279936, 9533376)$ $\implies$ identical mean ($288$) and strictly positive spectral variance surplus $+576 = 24^2$, analytically explaining $\delta_{\mathrm{CW}}^{D_4} < 0$.
   - Degree-$4$ Hermite–Rolle bounds using only $[8, 72]$ and moments $k=1..4$: $34.507850 \le \langle\ln\det' H_{\mathrm{alt}}\rangle_{\mathrm{BZ}} \le 34.702564$ ($0.56\%$ relative width around $34.625820$).

3. **Equilibrated Large-Volume $L = 6$ 4D $\mathrm{SU}(3)$ Cabibbo–Marinari ($1\,\mathrm{HB}+3\,\mathrm{OR}$) QMC Campaign (`648` sites, `7,776` links, `20,736` $K_3$, `46,656` $P_{\mathrm{tet}}$, 18 chains):**
   - Machine-precision $\mathrm{SU}(3)$ integrity: worst-case unitarity error $1.11\times 10^{-15}$, determinant error $1.34\times 10^{-15}$; local $\mathrm{SU}(3)$ gauge invariance of $90^\circ$ and $60^\circ$ Wilson loops verified to $< 10^{-13}$; microcanonical overrelaxation $|\Delta S_{\mathrm{OR}}| < 10^{-10}$; all $18$ chains pass two-half stationarity ($\le 2.71\sigma$).
   - Exact $L=6$ $D_4$ $1$-gluon tree benchmark (`src/verify_l6_tree_propagator.py`, gauge residual $2.13\times 10^{-15}$): $R_{\mathrm{tree}}^{L=6}(2,2) = 1.318375$ and exact cubic-torus $3\times 3$ wrap splitting ($12$ disjoint pairs $+0.003700$ vs $6$ coordinate-plane pairs $-0.035883$, average $-0.009494$).
   - Across $\beta \in \{1.5, 1.7, 1.9, 2.1, 2.4\}$, both magic $w^*=2/3$ and pure $K_3$ ($w=1$) sit cleanly below $R_{\mathrm{tree}}^{L=6}(2,2) = 1.3184$ toward $\sqrt{3}/2 = 0.8660$ ($5$-coupling unweighted means $1.2310\pm 0.0120$ vs $1.2295\pm 0.0073$, statistically indistinguishable at $2\times 2$); Hot, $\mathbb{C}\mathrm{P}^2$, and Cold starts all collapse within $0.05\%$–$0.08\%$ ($< 1.9\sigma$) at $\beta = 1.5, 2.0$; and weak-coupling $\beta = 10.0$ confirms the $\frac{4}{3}$ plaquette duality to $6$-digit precision ($1.32398 \pm 0.00004$ for magic; $1.32498 \pm 0.00003$ for pure $K_3$).

## Reproducibility

```bash
# 1. Zero-float AST-audited SymPy verification (10/10 certificates)
python src/verify_zero_float.py

# 2. Exact L=6 D_4 1-gluon tree-level propagator benchmark
python src/verify_l6_tree_propagator.py

# 3. Standalone Lean 4.36.0 formalization (14/14 theorems, 3,026 lines, zero imports, zero sorry, zero native_decide)
lean -DwarningAsError=true lean/D4GlobalCosetGapPositivstellensatz.lean

# 4. Full pytest regression suite (16/16 tests)
pytest -v tests/test_verify.py

# 5. Large-volume L=6 4D SU(3) Cabibbo-Marinari (1 HB + 3 OR) QMC campaign (18 chains)
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python src/verify_l6_su3_rotational_isotropy.py

# 6. Regenerate Type-42 vector PDF figures & compile paper
python src/make_figures.py
pdflatex paper.tex && pdflatex paper.tex && pdflatex paper.tex
```
