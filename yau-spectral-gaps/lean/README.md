# Lean guide for YauSpectral

Lean and Mathlib are pinned to `v4.37.1`. The [entry point](YauSpectral.lean) re-exports both branches of the proof. The namespace is `YauSpectral`. The code uses the standard Lean foundations and explicit theorem parameters. The [audit](Audit.lean) lists all 56 named theorems. See [axioms.txt](axioms.txt) for the actual output.

## Conventions

In the manuscript the first eigenvalue is indexed by 1. In Lean a spectrum has type `Levels := ℕ → ℝ`, so `s 0` denotes the first eigenvalue and `gap s = s 1 - s 0`. Eigenvalues are counted with multiplicity. `Shifted s base` quantifies over every fixed index. `Escape s base` adds divergence of the first eigenvalue to negative infinity. The error at stage j is 1/(j+1).

For an application, take M to consist of metrics in the fixed class for the local constructions, and fix the background and the nonzero coupling. The convergence argument in Section 4 also applies to a larger ambient space. The formal statements do not require M to have a geometric structure. All operators, curvature integrals and norms enter through their specified numerical values and estimates.

## What is proved

| Paper | Lean declarations | Deduction |
| --- | --- | --- |
| §2 | [Local](YauSpectral/Local.lean) · `amplitude`, `negative_test`, `local_moment`, `gap_lower`, `gap_upper` | Cancel the mixed terms, choose an amplitude for either sign of c, estimate the Rayleigh quotient, find a nonzero vector in the kernel of a moment on two modes and obtain two-sided gap bounds. |
| Lemma 3.1 | [Projection](YauSpectral/Projection.lean) · `overlap_zero`, `Projection.upper` | Control the overlap and the energy lost by projection, including the case of an unbounded first eigenvalue. |
| Lemma 3.2 | [Compactness](YauSpectral/Compactness.lean) · `Frame.no_deficit`, `Patch.prescribe`, `Patch.uniform_lower` | Apply the intermediate value theorem, bound the scaled local mass and Dirichlet energy, then rule out a uniform deficit by contradiction along a sequence of arbitrary frequencies. |
| Theorem 1.1 | [Diagonal](YauSpectral/Diagonal.lean) and [Profiles](YauSpectral/Profiles.lean) · `Patch.diagonal`, `Patch.escape_with_convergence`, `Patch.fixed_with_convergence` | Choose one scale for the first j+1 constraints. Allow either order of scale selection. Prove the spectral shift, the gap limit in the escaping case and convergence for every index in a family of metric errors. |
| Corollary 3.3 | [Insertion](YauSpectral/Insertion.lean) and [Applications](YauSpectral/Applications.lean) · `finite_insertion_of_patches` | Insert a finite nondecreasing list, including repeated entries. At each step approximate the tail to within ε/4 and lower the requested new entry by ε/2 to make insertion strict. |
| Theorem 1.2, sufficiency | [Endpoint](YauSpectral/Endpoint.lean) · `one_sign`, `Energy.absorb`, `Test.compare`, `spectral_convergence` | Pass from one sign to the absolute curvature bound. Absorb the log-gradient term, obtain relative bounds on shifted Rayleigh quotients and squeeze every eigenvalue. |
| Theorem 1.2, necessity | [Weights](YauSpectral/Weights.lean) and [Surface](YauSpectral/Surface.lean) · `power_examples`, `surface_examples` | Choose arbitrarily small radii for the power gauge or arbitrarily long annuli for the logarithmic gauge. Prove both integral conclusions and the spectral shift. |
| Growth criterion | [Criterion](YauSpectral/Criterion.lean) · `power_criterion`, `surface_criterion` | Under the corresponding inputs, the one-sided bound guarantees spectral convergence exactly when W eventually dominates a positive multiple of the gauge. |
| §6 | [Projective](YauSpectral/Projective.lean) and [Applications](YauSpectral/Applications.lean) · `projective_second`, `mean_zero_lower`, `stable_gap` | Recover the projective constant, then derive a quantitative gap bound from the two uses of mean-zero stability. |

## Where the mathematical hypotheses enter

* **Local geometry.** `Patch` supplies a perturbation family, continuity of its lowest eigenvalue in the normalized amplitude A/A*, and a scaled test energy and mass estimate at amplitude one. The inverse squared radius is t. A fixed lower frequency cutoff is absorbed in the index N. The coordinate construction, support, curvature and integration identities, Harnack and Poincaré inequalities are external. The scalar computations in `Local` illustrate how the corresponding estimates are used. In particular `Frame.moment` takes the resulting uniform local inequality as data.
* **Compactness and upper tests.** `Frame` represents normalized combinations in a low spectral subspace subject to a single local constraint. Its field `extract` requires a compactness theorem given uniform mass and energy bounds. This supplies a common subsequence, convergence of form pairings and a background min–max witness. `Projection` assumes normalized cutoff tests with a bounded product of the ground energy and the overlap, and the projected min–max inequality. For a fixed first level it requires vanishing overlap, the step that uses removability in complex dimension at least two. The dimension and spectral interpretation of trial spaces are analytic inputs.
* **Metric convergence.** `Patch.Close` asks for small errors uniformly in amplitude on an exhaustion of the desired exponents. For Hölder bounds use `cofinal_fast` with frequency chosen last. For subcritical curvature bounds use `cofinal_slow` with radius chosen last. Establishing the estimates for actual Hölder or curvature norms requires interpolation and the coordinate estimates. The abstract diagonal proof uses a ground energy of base(0) − 1 − j to stay below the spectrum even at the first stage.
* **Endpoint.** `Energy` uses normalized integrals, divided by the background form after a fixed positive shift. The bound for one sign comes from Sobolev or Moser–Trudinger. The signed estimate, integration by parts and mixed-term bound are supplied separately. `Comparisons` requires one test in each direction of min–max. `EndpointInput` packages the passage from the curvature and metric hypotheses to these inequalities. The proof permits either sign. For the equivalence, the chosen sign must be fixed across the sequence.
* **Weights.** `Weak` uses the quantified small-ratio formulation of the liminf hypothesis. Only large positive arguments matter. In dimensions at least two the geometric estimate `volume` bounds the local contribution by F(N)ⁿ W(x)/xⁿ⁻¹ where x = F(N)t. In dimension one `Surface` takes the annular estimates for integrals, a cutoff Rayleigh test and a disk-mean test coming from the trace and radial inequalities. The width selection, exponential radius bound, comparison with the cutoff energy and limiting arguments are formalized. The full and one-sided integrals are abstract functions I and one. Their comparison is an explicit hypothesis.
* **Projective case.** The centered projective map, its differential and the summed Rayleigh estimate are inputs. For the last proposition the Lean proof replaces subsequential measure concentration by a finite cover. Use balls whose doubled balls have relative volume at most 1/16, possible uniformly under metric comparison. One ball has ground-state mass at least δ, the reciprocal of the cover size. A cutoff supported on the doubled ball gives the variance, energy and Cauchy–Schwarz estimates in `Localization`. Lean derives the lower bound −max(32C/δ, |K|/2), where K is c times the average scalar curvature.

These interfaces leave the realization of the analytic hypotheses open. The audit reports dependencies of the **conditional proofs**. It does not establish those hypotheses on Kähler manifolds.

## Reproduction

From the repository root, after fetching the shared Mathlib cache, run

```sh
lake build YauSpectral
lake env lean yau-spectral-gaps/lean/Audit.lean
```

Alternatively run `lake exe cache get`, `lake build` and `lake env lean Audit.lean` in this directory. The standalone manifest uses the same dependency revisions. No local LeanGeoPDE installation is required.
