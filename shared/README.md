# Shared Lean library

Run `lake build Playground` at the repository root. Lake stores compiled modules in the root `.lake/build` and resolves Mathlib through one locked dependency graph. Use `import Playground` for the full library or one of the paths below for a smaller dependency tree. No paper imports the full development of another paper.

| Import | Declarations in the Playground namespace | Use |
| --- | --- | --- |
| `RealK.MatrixLimits` | `inv_tendsto`, `mv_tendsto`, `solve_cont` | Invertible limiting real matrix, convergence of solutions |
| `YauEigenZero.Quadratic` | `hasDerivAt_zero_of_sq_bound`, `continuousAt_zero_of_sq_bound` | A quadratic envelope at a zero |
| `YauSpectral.Estimates` | `tendsto_zero_of_abs_bound`, `two_modes` | Error estimates on arbitrary filters, one linear constraint on two modes |
| `Playground.Comparison` | `common_scale`, `common_tolerance`, `pinch` | Choose a uniform perturbation scale, compare extrema with a positive reference |
| `Playground.Actions` | `fixed_image`, `finite_kernel`, `descend_finite`, `exponent_survives`, `injective_restriction`, `quotient_action` | Equivariance, finite stabilizers and quotients, detecting infinite order |
| `Playground.Tridiagonal` | `Chain.rank_bound`, `Chain.resonance` | Tridiagonal pairings of vectors with linear forms over a field |

The first three modules are factored out of the original papers. Their source files stay in the respective standalone Lean trees so those builds remain independent. Each proof has one source. The shared entry point imports only these small modules. Geometry-specific models, operator data and fixed numerical examples remain with each paper.

## Adding another paper

1. Run `python shared/new_paper.py MyNextPaper` at the root with Python 3.11 or later, or register the target [manually](../README.md#adding-a-new-project). [中文使用说明](USAGE.zh-CN.md)
2. Import the relevant modules above. Keep generic additions in `shared/lean/Playground/` and expose them from [Playground.lean](lean/Playground.lean). Avoid a dependency from a shared module back to the paper using it.
3. Add `#print axioms` entries to [Audit.lean](lean/Audit.lean) and to the new target's audit. Run `python shared/check.py` from the repository root to build and compare the checked-in reports. For intentional report changes review the output of `lake env lean shared/lean/Audit.lean` before updating the report.
4. Reuse the same checkout and run `lake build <target>`. Lake recompiles changed modules and their dependents. Keep `.olean` files and machine-specific paths out of Git. On a fresh checkout use `lake exe cache get` once. Recheck the toolchain and package revisions before sharing dependencies across installations.

The [audit report](lean/axioms.txt) records kernel axioms. Mathematical hypotheses are explicit arguments of the statements and need separate review.
