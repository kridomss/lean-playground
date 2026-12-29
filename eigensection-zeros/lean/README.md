# Lean 4 Proofs for *Counterexamples to Eigenvalue Bounds on Zero-Set Volumes of Dolbeault Eigensections*

This directory contains the Lean 4 formalization accompanying the [manuscript](../paper/main.pdf) ([LaTeX source](../paper/main.tex)).

* **Toolchain:** Lean `v4.37.1` (`leanprover/lean4:v4.37.1`)
* **Dependency:** `mathlib` `v4.37.1`
* **Audit status:** `0` `sorry` / `admit`, `0` custom axioms. All 45 exported lemmas and theorems checked in [VerifyAxioms.lean](YauEigenZero/VerifyAxioms.lean) depend only on `propext`, `Classical.choice`, and `Quot.sound` (recorded in [axioms.txt](axioms.txt)).

## Reproducing the checks

### Recommended: from the monorepo root (shared Mathlib cache)

From the root of [`lean-playground`](../../README.md), run:

```sh
lake exe cache get
lake build YauEigenZero
lake env lean eigensection-zeros/lean/YauEigenZero/VerifyAxioms.lean
```

### Standalone (inside `eigensection-zeros/lean`)

```sh
lake exe cache get
lake build YauEigenZero
lake env lean YauEigenZero/VerifyAxioms.lean
```

## Paper-to-Lean correspondence

References follow equation and section numbers in [paper/main.tex](../paper/main.tex).

| Paper Section / Result | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| **Section 2:** Kähler metric $g_B$ and positive amplitude $F$ (eqs. (3)–(4)), bounds $99/100 \le F \le 101/100$, $100\lvert F''\rvert \le 18$, $g_{B,xx} = 1 - F''/F \ge 9/11 > 0$ | `YauEigenZero/MetricAndLevels.lean` | `F`, `gB_xx`, `hasDerivAt_F`, `hasDerivAt_FDeriv1`, `continuous_FDeriv2`, `F_bounds`, `abs_FDeriv2_le`, `gB_xx_ge` |
| **Section 2, Lemma 1:** Exact $4N$ regular crossings of $F(x) = a$ for $a \in [1 + e^{-2\pi N}/200, 1 + e^{-2\pi N}/50]$ and $4N$ disjoint monotone intervals | `YauEigenZero/MetricAndLevels.lean` | `lemma1_regular_levels`, `exists_4N_monotone_intervals` |
| **Section 3:** Quotient four-torus `TorusB` $= (\mathbb{R}/2\pi\mathbb{Z})^4$, local Dolbeault Laplacian $\Box_B$, eigenmodes $F(x)e^{i(y+kv)}$ and $e^{i(u+kv)}$, family $s_t$ (eq. (6)) and endpoint $s_0$ at eigenvalue $(1+k^2)/2$, descent to `TorusB × ℂ` | `YauEigenZero/TorusCounterexample.lean` | `TorusB`, `boxB`, `boxB_mode1`, `boxB_mode2`, `sectionSt`, `sectionEndpoint`, `sectionSt_periodic_torusB`, `sectionStTorusB`, `sectionEndpointTorusB`, `boxM_sectionSt`, `boxM_sectionEndpoint` |
| **Section 4:** Nonvanishing at $[0:1]$, local zero equation (8), transversality of $s_t$ and $s_0$, path-connectedness of $Z(s_t)$ on $\mathbb{R}^4 \times \mathbb{C}$ and `TorusB × ℂ`, decomposition of $Z(s_0)$ into $m$ slices of pullback 4-volume $m\mathrm{Vol}(B)$ | `YauEigenZero/TorusCounterexample.lean` | `sectionSt_at_infinity_ne_zero`, `sectionSt_zero_iff`, `sectionSt_transverse`, `sectionEndpoint_transverse`, `isPathConnected_zeroSet_sectionSt`, `isPathConnected_zeroSet_sectionStTorusB`, `sectionEndpoint_zeroSet_eq_slices`, `graphVolumeElem_const_slice`, `endpointZeroSetVolume`, `endpointZeroSetVolume_eq` |
| **Section 5:** $4\times 4$ pullback Riemannian Gram determinant derivation of the sheet density (eq. (10)), Fubini–Study unit-disc area $\pi/2$, unboundedness $V(t) \ge 8\pi^3 N$ for $t \ge 200 e^{2\pi N}$ (eq. (9)), integrable majorant $1 \le \rho_t \le 100(1+t)^2 \rho_1$, continuity on $(0,\infty)$, and $\lim_{t \to 0^+} V(t) = m\mathrm{Vol}(B)$ | `YauEigenZero/TorusCounterexample.lean` | `graphPullbackGram`, `graphVolumeElem`, `graphPullbackGram_det_eq_sheetDensity_sq`, `fubiniStudy_unitDisc_area`, `regular_sheet_window`, `zeroSetVolume`, `zeroSetVolume_ge_unbounded`, `sheetDensity_le_dom`, `integrableOn_sheetDensity_one`, `continuousOn_zeroSetVolume`, `tendsto_zeroSetVolume_zero` |
| **Section 1, Theorem 1 & Disproof of Yau's Problem 2019004:** Closed half-line range $[m\mathrm{Vol}(B), \infty)$ attained by $\lbrace s_0 \rbrace \cup \lbrace s_t \rbrace_{N \ge 1, t > 0}$, disproof of upper/lower bounds, and arbitrary cross-power volume ratios $r > 0$ at a common eigenvalue | `YauEigenZero/TorusCounterexample.lean` | `theorem1_every_larger_volume`, `theorem1_half_line_range`, `theorem1_explicit_family_half_line`, `disproof_yau_2019004_upper`, `endpoint_ratio_le`, `disproof_yau_2019004_lower`, `disproof_yau_2019004_power_ratio` |
| **Section 6, Theorem 2** ($\mathbb{C}\mathbb{P}^1$): Positive curvature of $\mathcal{O}(m)$, homogeneity of (12), eigenvalue $\Box_m s = 2k(k+m+1)s$ (13) on both affine charts $U_0 = \lbrace [1:z] \rbrace$ and $U_1 = \lbrace [w:1] \rbrace$ covering `CP1`, localization to $D_0, D_1$, Jacobians (indices $+1$ and $-1$), global zero count $\lvert Z(s)\rvert = 2k + m$ on `CP1`, and linear ratio decay $\le 3/(2k) \to 0$ | `YauEigenZero/ProjectiveLineCounterexample.lean` | `curvature_Om_pos`, `cp1Section_homogeneous`, `realJac_eq_norm_sq_sub`, `boxCP1_cp1Section`, `boxCP1_chart2_cp1Section`, `CP1`, `cp1_cover`, `cp1ZeroSet`, `cp1ZeroSet_ncard`, `cp1Section_zero_in_discs`, `disc1_zero_pos_jac`, `disc2_zero_neg_jac`, `disc1_zeros_ncard`, `disc2_zeros_ncard`, `theorem2_projective_line`, `disproof_lower_bound_linear_CP1` |

## Scope and boundary with the manuscript

1. **Coordinate operators and quotient spaces vs. abstract bundle theory:** Lean defines the quotients `TorusB` and `CP1`, proves periodicity/homogeneity, and verifies the coordinate eigenvalue equations for `boxB` (on $\mathbb{R}^4$) and `boxCP1` (on both charts $U_0, U_1$ covering `CP1`). Identifying these coordinate operators with the global $L^2$-adjoint Dolbeault Laplacian $\Box_m = \bar{\partial}^{\ast}\bar{\partial}$ on $L^{\otimes m}$ is carried out analytically in Section 3 (eq. (5)) and Section 6.
2. **Pullback Gram determinant vs. Hausdorff 4-measure** $\mathcal{H}^4(Z(s_t))$: `graphPullbackGram_det_eq_sheetDensity_sq` derives the sheet density (10) from the $4\times 4$ pullback Riemannian Gram determinant on a local smooth graph, and `endpointZeroSetVolume_eq` computes the exact pullback 4-volume $m\mathrm{Vol}(B)$ of the $m$ slices in $Z(s_0)$. Identifying the integral `zeroSetVolume` (eq. (11)) with the ambient Hausdorff measure $\mathcal{H}^4(Z(s_t))$ uses the $m$-sheeted covering over $B\setminus E$ and area formula in Section 5.
3. **Explicit family** $\lbrace s_0, s_t \rbrace$ **vs. arbitrary transverse sections:** `theorem1_explicit_family_half_line` establishes $[m\mathrm{Vol}(B), \infty)$ for the explicit family $\lbrace s_0, s_t \rbrace$ (and `isPathConnected_zeroSet_sectionStTorusB` proves path-connectedness of $Z(s_t)$ on `TorusB × ℂ`), which suffices for all counterexample conclusions. The topological degree lower bound (7) and slice rigidity for arbitrary transverse sections outside $\lbrace s_0, s_t \rbrace$ are proved analytically in Section 4.
4. **Zero counting on** $\mathbb{C}\mathbb{P}^1$: Instead of boundary winding numbers, `ProjectiveLineCounterexample.lean` establishes `#(Z(s) ∩ D_0) = k + m` and `#(Z(s) ∩ D_1) = k` directly via the Banach Fixed Point Theorem (`ContractingWith.fixedPoint`) on the closed discs of radius $1/4$ and lifts them to `(cp1ZeroSet m k).ncard = 2 * k + m`.
