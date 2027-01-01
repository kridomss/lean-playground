# lean-playground

A monorepo for Lean 4 formalizations, companion proofs for mathematical papers, and experiments.

All projects share a single root [lakefile.toml](lakefile.toml), [lean-toolchain](lean-toolchain), and [lake-manifest.json](lake-manifest.json) pinned to **Lean `v4.37.1`** and **`Mathlib v4.37.1`**, so `Mathlib` and its precompiled `.olean` cache only need to be fetched once for the entire repository.

The [shared proof library](shared/README.md) collects frequently reused analysis, linear algebra and group action lemmas. Run `lake build Playground` once and import selected modules in future papers.

## Projects

| Directory | Lake Target | Description | Links |
| :--- | :--- | :--- | :--- |
| [`eigensection-zeros/`](eigensection-zeros/) | `YauEigenZero` | Counterexamples to upper, lower, and cross-power zero-set volume estimates for Dolbeault eigensections (Yau's Problem 2019004) on $B \times \mathbb{C}\mathbb{P}^1$ and $\mathcal{O}(m) \to \mathbb{C}\mathbb{P}^1$ (45 audited theorems). | [README](eigensection-zeros/README.md) · [Paper (PDF)](eigensection-zeros/paper/main.pdf) · [Lean guide](eigensection-zeros/lean/README.md) · [Axioms](eigensection-zeros/lean/axioms.txt) |
| [`real-k-polystability/`](real-k-polystability/) | `RealK` | Selected Lean 4 proofs and SymPy checks for *Real K-Polystability and Constant Scalar Curvature* (46 audited theorems). | [README](real-k-polystability/README.md) · [Paper (PDF)](real-k-polystability/paper/main.pdf) · [Lean guide](real-k-polystability/lean/README.md) · [Axioms](real-k-polystability/lean/axioms.txt) |
| [`yau-spectral-gaps/`](yau-spectral-gaps/) | `YauSpectral` | Conditional proofs of spectral gap growth, eigenvalue insertion and one-sided curvature criteria for scalar curvature potentials, motivated by Yau's Problem 2016007. Geometry and PDE estimates are explicit hypotheses (56 audited theorems). | [README](yau-spectral-gaps/README.md) · [Lean guide](yau-spectral-gaps/lean/README.md) · [Axioms](yau-spectral-gaps/lean/axioms.txt) |
| [`yau-positive-scal/`](yau-positive-scal/) | `YauPositiveScal` | Conditional proofs for stratified homotopy spheres, braid degree bounds and the equivariant projective embedding obstruction (33 audited theorems). | [Scope and assumptions](yau-positive-scal/README.md) · [Paper (PDF)](yau-positive-scal/paper/main.pdf) · [LaTeX source](yau-positive-scal/paper/main.tex) · [Axioms](yau-positive-scal/lean/axioms.txt) |
| [`yau-robin-spectrum/`](yau-robin-spectrum/) | `RobinSpectrum` | Conditional proofs for simultaneous simplicity, continuous eigenvalue branches and small Robin gaps (Yau's Problem 2019005, 49 audited theorems). | [Scope and assumptions](yau-robin-spectrum/README.md) · [Paper (PDF)](yau-robin-spectrum/paper/Yau_2019005_Robin_Spectrum.pdf) · [LaTeX source](yau-robin-spectrum/paper/Yau_2019005_Robin_Spectrum.tex) · [Axioms](yau-robin-spectrum/lean/axioms.txt) |

## Quick Start (Shared Mathlib Cache)

With [`elan`](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
# 1. Download the precompiled Mathlib cache once for all projects
lake exe cache get

# 2. Build the shared library and all papers
lake build
```

You can also build and audit a single project from the root without creating duplicate `.lake` directories:

```sh
# Eigensection zeros (Yau's Problem 2019004)
lake build YauEigenZero
lake env lean eigensection-zeros/lean/YauEigenZero/VerifyAxioms.lean

# Real K-polystability
lake build RealK
lake env lean real-k-polystability/lean/Audit.lean

# Spectral gaps for scalar curvature potentials
lake build YauSpectral
lake env lean yau-spectral-gaps/lean/Audit.lean

# Stratified spheres and projective representations
lake build YauPositiveScal
lake env lean yau-positive-scal/lean/Audit.lean

# Robin spectrum
lake build RobinSpectrum
lake env lean yau-robin-spectrum/lean/Audit.lean

# Build and verify all checked-in theorem reports
python shared/check.py
```

The first three projects also retain standalone `lean/lakefile.toml`, `lean/lean-toolchain`, and `lean/lake-manifest.json` for archival reference. Build YauPositiveScal and RobinSpectrum from the root to resolve the shared imports.

## Adding a New Project

[中文缓存与新论文指南](shared/USAGE.zh-CN.md)

From the repository root, create a new library with Python 3.11 or later. This registers the target in the root Lake file and imports `Playground` in the new source file. Use `--dir my-paper` to choose a directory.

```sh
python shared/new_paper.py MyNextPaper
lake build MyNextPaper
```

For manual setup, follow these steps.

1. Create `<project-name>/lean/<LibName>.lean` (and optional submodules under `<project-name>/lean/<LibName>/`).
2. Add a `[[lean_lib]]` entry to the root [lakefile.toml](lakefile.toml) (and append `<LibName>` to `defaultTargets` if desired):
   ```toml
   [[lean_lib]]
   name = "MyProject"
   srcDir = "my-project/lean"
   ```
3. Build from the repository root with `lake build MyProject`.

## Repository Hygiene

* `.lake/` directories and build artifacts (`*.olean`, `*.ilean`, `*.ir`, `*.trace`) are excluded via [.gitignore](.gitignore).
* Compiled archival PDFs (`*/paper/main.pdf`) are tracked; temporary LaTeX build files (`*.aux`, `*.log`, `*.out`, `paper/build/`) are ignored.
