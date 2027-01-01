# Simultaneous simplicity and small gaps for the Robin Laplacian

[Paper](paper/Yau_2019005_Robin_Spectrum.pdf) · [LaTeX](paper/Yau_2019005_Robin_Spectrum.tex) · [Lean entry point](lean/RobinSpectrum.lean) · [Audit](lean/Audit.lean) · [Kernel report](lean/axioms.txt)

This paper concerns Yau's Problem 2019005. The Lean companion checks **conditional deductions** in Sections 2–6. The spectral quantities are real-valued data. The companion does not construct a self-adjoint Laplacian on a manifold.

## Reproduce the checks

Run from the repository root with the pinned Lean and Mathlib versions.

```sh
lake build RobinSpectrum
lake env lean yau-robin-spectrum/lean/Audit.lean
python shared/check.py
```

To rebuild the PDF run `latexmk -pdf -halt-on-error Yau_2019005_Robin_Spectrum.tex` in [paper](paper/). The bibliography is part of the source.

## Reading the formalization

The collaborators' initial Lean 4.14 draft supplied the module names and several proof arguments. This revision ports the proofs to the root toolchain and replaces the draft's global assumptions with hypotheses on the data used by each argument. The high-frequency test reuses `Playground.tendsto_zero_of_abs_bound` from the [shared library](../shared/README.md).

In [Basic](lean/RobinSpectrum/Basic.lean), Lean index `k` represents paper index `k + 1`. Accordingly `p k a` is the mass at parameter `a` in **the first k + 1 modes**. The lower block includes index `k`. The upper block starts at `k + 1`. The Weyl variable in the code is `k + 1` and the boundary dimension is `m = d − 1`.

| Manuscript | What Lean proves | Main inputs from the paper |
| --- | --- | --- |
| §§2–3, Theorem 1.1 | [Perturbation](lean/RobinSpectrum/Perturbation.lean) verifies the matrix variation identity, the pointwise trace-free argument, the oscillatory test contradiction and the countable exceptional-set argument. [Exceptional](lean/RobinSpectrum/Exceptional.lean) checks the rank-one correction and compact projection step. | The local spectral frames, unique continuation, shape derivatives and Sobolev estimates. The geometric proof must supply a countable covering by closed local pieces and avoidance in every neighborhood. |
| §4, Theorem 1.2 | [BranchMotion](lean/RobinSpectrum/BranchMotion.lean) proves the derivative identity and constructs a sequence of exact consecutive coincidences escaping to negative infinity. [Limits](lean/RobinSpectrum/Limits.lean) proves both endpoint alternatives. | Ordered motion and discreteness, monotonicity of the selection, the integrated upper bound on a positive tail and integrated growth off the Dirichlet spectrum on a negative tail. |
| §5, Theorem 1.3 | [SmallGaps](lean/RobinSpectrum/SmallGaps.lean) and [Projection](lean/RobinSpectrum/Projection.lean) check the boundary cancellation, half-mass selection, both infinite-series estimates, derivative bounds and the mean value argument. [Scale](lean/RobinSpectrum/Scale.lean) derives the location, expansion, gap and diameter estimates. [Selection](lean/RobinSpectrum/Selection.lean) assembles `selected_gaps` for every sequence of negative half-mass parameters. | Quasimode construction, mass convergence, the residual and two block masses in `Test`, and two fixed-energy Weyl limits in `LevelData`. The width estimate uses the slope inequality on intervals joining two window points. |
| §5, Corollary 5.2 and Proposition 5.3 | [Multiplicity](lean/RobinSpectrum/Multiplicity.lean) proves the closed-graph mass selection argument. [Barriers](lean/RobinSpectrum/Barriers.lean) uses first and last contact to prove eventual confinement between two moving bounds. | Compactness and connectedness of the admissible mass fibers, and the integrated derivative inequalities on excursions beyond the error bounds. |
| §6, Propositions 6.1 and 6.2 | [DirichletToNeumann](lean/RobinSpectrum/DirichletToNeumann.lean) proves continuity of the inverse, the left pole, local constancy of the index from strict gaps and the finite right limit. [Multiplicity](lean/RobinSpectrum/Multiplicity.lean) checks the scalar identities for a weak limit at fixed energy. | Robin duality and ordered motion. Analytic continuation, weak compactness, the Green identities and interior regularity are justified in the paper. |

The [49 audited declarations](lean/Audit.lean) use only the standard kernel axioms recorded in the report. Kernel auditing does not verify the mathematical hypotheses in the table.
