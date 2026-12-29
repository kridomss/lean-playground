# Counterexamples to Eigenvalue Bounds on Zero-Set Volumes of Dolbeault Eigensections

*Arbitrary zero-set volumes on* $B \times \mathbb{C}\mathbb{P}^1$ *and sparse zeros on* $\mathcal{O}(m) \to \mathbb{C}\mathbb{P}^1$

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Guide to the Lean proofs](lean/README.md) · [Axiom audit](lean/axioms.txt)

Yau's Problem 2019004 (*Notices Int. Congr. Chin. Math.* **7** (2019), no. 2, p. 72) asks whether the real codimension-two zero-set volume $\mathcal{H}^{2n-2}(Z(s))$ of a Dolbeault eigensection $\Box_1 s = \lambda s$ ($\lambda > 0$) of a Hermitian holomorphic line bundle $L$ admits two-sided bounds $c\lambda^2 \le \mathcal{H}^{2n-2}(Z(s)) \le C\lambda^2$, and how these volumes relate across tensor powers $L^{\otimes m}$.

The paper constructs counterexamples to both questions:

1. **Product counterexample (Theorem 1).** On $M = B \times \mathbb{C}\mathbb{P}^1$ with a smooth Kähler metric $g_B$ on a product $B$ of two elliptic curves and $L = \mathrm{pr}_{\mathbb{C}\mathbb{P}^1}^{\ast}\mathcal{O}(1)$, for every $m, k \ge 1$ the four-volumes of transverse eigensections of $L^{\otimes m}$ at eigenvalue $\lambda_k = (1 + k^2)/2$ fill the closed half-line $[m\mathrm{Vol}(B), \infty)$, with connected zero sets above the endpoint. In particular, $\mathcal{H}^4(Z(s))$ is unbounded at each fixed eigenvalue, remains equal to $\mathrm{Vol}(B)$ at the endpoint as $\lambda_k \to \infty$, and attains every positive volume ratio $r > 0$ between distinct tensor powers at the same eigenvalue.
2. **Positive line bundle counterexample (Theorem 2).** On $\mathbb{C}\mathbb{P}^1$ with the Fubini–Study metric and the positive bundle $\mathcal{O}(m)$, for every $k \ge m \ge 1$ there is a transverse eigensection with $\Box_m s = 2k(k+m+1)s$ and exactly $2k + m$ simple zeros ($k + m$ of index $+1$ and $k$ of index $-1$), so $\lvert Z(s)\rvert/\lambda \to 0$ as $k \to \infty$.

## What the code checks

The Lean 4 formalization verifies the coordinate, algebraic, analytic, and quotient-space core of both constructions using only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `sorry`. The global complex-manifold/line-bundle $L^2$-adjoint setup for (5), the $m$-sheeted covering identification of the sheet-density integral (11) with $\mathcal{H}^4(Z(s_t))$, and the topological degree lower bound (7) for *arbitrary* transverse sections outside the explicit family $\lbrace s_0, s_t \rbrace$ remain analytical arguments in the paper.

| Manuscript | Lean 4 (`YauEigenZero`) |
| --- | --- |
| Section 2 & Lemma 1 | Smoothness and derivative bounds for $F$, $g_{B,xx} = 1 - F''/F \ge 9/11 > 0$, exact $4N$ regular crossings of $F(x) = a$ |
| Section 3 | Quotient four-torus `TorusB` $= (\mathbb{R}/2\pi\mathbb{Z})^4$, coordinate Dolbeault operator `boxB`, eigenmodes and eigenvalue $(1+k^2)/2$ for $s_t$ and $s_0$ |
| Section 4 | Nonvanishing at $[0:1]$, transversality of $s_t$ and $s_0$, path-connectedness of $Z(s_t)$ on `TorusB × ℂ`, decomposition of $Z(s_0)$ into $m$ slices of pullback 4-volume $m\mathrm{Vol}(B)$ |
| Section 5 & Theorem 1 | $4\times 4$ pullback Riemannian Gram determinant formula for the sheet density (10), unit-disc area $\pi/2$, domination bound, 2D integrability, continuity, $t \to 0^+$ limit, unboundedness $\ge 8\pi^3 N$ (9), half-line attainment $[m\mathrm{Vol}(B), \infty)$ for $\lbrace s_0, s_t \rbrace$, disproof of upper/lower bounds, and arbitrary cross-power ratios $r > 0$ |
| Section 6 & Theorem 2 | Positive curvature of $\mathcal{O}(m)$, homogeneity of (12), eigenvalue equation (13) on both affine charts $U_0$ and $U_1$ covering the quotient `CP1`, localization to $D_0, D_1$, Jacobian signs, exact global zero count $\lvert Z(s)\rvert = 2k + m$ via the Banach Fixed Point Theorem, and linear decay $\le 3/(2k) \to 0$ |

See the [Lean proof guide](lean/README.md) for the full declaration-level index and formalization scope.

## Reproduce the results

### Lean proofs (using the shared monorepo cache)

From the root of [`lean-playground`](../README.md), fetch the shared Mathlib cache once and build `YauEigenZero`:

```sh
lake exe cache get
lake build YauEigenZero
lake env lean eigensection-zeros/lean/YauEigenZero/VerifyAxioms.lean
```

Alternatively, `eigensection-zeros/lean/` also contains a standalone `lakefile.toml`, `lean-toolchain`, and `lake-manifest.json` pinned to Lean `v4.37.1` / Mathlib `v4.37.1`:

```sh
cd eigensection-zeros/lean
lake exe cache get
lake build YauEigenZero
lake env lean YauEigenZero/VerifyAxioms.lean
```

The [recorded audit output](lean/axioms.txt) checks all 45 exported lemmas and theorems; only `propext`, `Classical.choice`, and `Quot.sound` occur.

### Manuscript

With pdfLaTeX installed, run from `eigensection-zeros/paper`:

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The compiled output matches the [archived PDF](paper/main.pdf).
