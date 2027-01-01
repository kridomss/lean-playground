# Spectral gaps for scalar curvature potentials

This project accompanies *On spectral gaps for scalar curvature potentials in a fixed Kähler class*, motivated by [Yau's Problem 2016007, p. 73](https://intlpress.com/api/bgcloud-front/resource/pdf/volume/1806612924875603969-1806612924875603969-ed8ca0ef1a2a6b3b2b4228ad76d86809.pdf#page=1).

**Scope.** Lean verifies implications from explicit geometric, variational and analytic hypotheses. In particular, the repository does not construct a Kähler metric in Lean or prove the analytic inputs for the operator $-\Delta_h+cR_h$. The distinction matters when citing the results.

The main sequence has one eigenvalue tending to $-\infty$ and, at every fixed index, the remaining spectrum tends to the background spectrum with a shift of one. The proof selects a single sequence for all indices. It also gives an alternative with prescribed ground energy, provided the stronger fixed-energy projection hypothesis holds. A second argument treats convergence under a one-sided curvature bound and its failure for slower-growing weights.

From the monorepo root run

```sh
lake build YauSpectral
lake env lean yau-spectral-gaps/lean/Audit.lean
```

See the [proof guide and assumptions](lean/README.md), [Lean entry point](lean/YauSpectral.lean) and [axiom report](lean/axioms.txt). The mathematical content is in the [source modules](lean/YauSpectral).

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)
