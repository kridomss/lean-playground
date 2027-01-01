# Stratified spheres and projective representations

*Positive scalar curvature on stratified manifolds and equivariant projective embeddings of Teichmüller space*

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)

The Lean files verify selected arguments under the hypotheses listed below. Run these commands at the **repository root**. This target depends on the [shared library](../shared/README.md).

```sh
lake build YauPositiveScal
lake env lean yau-positive-scal/lean/Audit.lean
python shared/check.py
```

The [entry point](lean/YauPositiveScal.lean) imports two independent arguments. All declarations below belong to `YauPositiveScal`. The [audit](lean/Audit.lean) lists 33 theorems. The [report](lean/axioms.txt) records kernel axioms. The mathematical assumptions appear in the theorem signatures and structures described below.

## Sections 2 and 3

* [Geometry](lean/YauPositiveScal/Geometry.lean) checks the quaternion norm identity and the cap denominator estimate. The three constructors of `Reference` encode the round coefficients outside the cap and the comparison coefficients inside it. The proof bounds the reciprocal from below by 1/2. The common modulus of continuity and a uniform linear error estimate give **one** scale for both extrema on every leaf. The shared comparison lemma then gives the two pinching inequalities.
* [Scalar](lean/YauPositiveScal/Scalar.lean) proves `stratified_sphere` for the stated dimensions and specializes it to `dimension_nine`. The sphere is chosen before the tolerance. The closed scalar curvature is 30 and the lower bound on the other leaves is 2/3 in dimension nine. The proof of `no_psc` uses positivity of the integrated lower bound for a nonzero spinor.

The types for spheres, metric choices and leaf indices are abstract. `GeometricInputs.gluing` supplies the nonzero-index sphere with its metric family and stratification. The intended strata predicate includes the totally geodesic round stratum and the foliated product complement. The differential-geometric estimates in `Family.comparison` and `Family.continuity` are hypotheses. The quaternion and denominator calculations are separate checks of ingredients. They do not construct the smooth family or prove its uniform C² bound. The trace formula and the integrated Dirac inequality under positive scalar curvature are also inputs.

## Section 5

* [RankOne](lean/YauPositiveScal/RankOne.lean) expands the braid relation for factored rank-one operators and proves vanishing for distant pairs. The resulting chain uses [Playground.Tridiagonal](../shared/lean/Playground/Tridiagonal.lean). A recurrence for linear relations gives the rank bound and resonance without computing minors.
* [Power](lean/YauPositiveScal/Power.lean) proves `rank_one`. With m = n − 1 the dimension is at least m − 1. In the critical dimension the cube on the first plane is scalar, the common kernel is fixed, and the power with exponent 3n is the identity. The common eigenvalue, distinct normalized lifts, and absence of a common fixed direction in independent plane coordinates are inputs.
* [Planes](lean/YauPositiveScal/Planes.lean) proves the direct-sum dimension estimate from separating operators. [Trace](lean/YauPositiveScal/Trace.lean) proves nondegeneracy of the trace pairing in coordinates for traceless complex 2 × 2 matrices. It rules out two independent pairs with all cross products anticommuting.
* [Braid](lean/YauPositiveScal/Braid.lean) proves `six_rank` by transporting equal images along the chain. Then `six_strands` and `braid_degree` handle the base and induction on strand number and degree. The result gives d ≥ n − 2 together with the critical power relation.

`Occurs` is an abstract relation on strand number, degree and a proposition describing triviality of the power. **The major representation-theoretic assumptions are in** `Reductions.base` **and** `Reductions.step`. They include the lift and composition-factor alternatives, parity and solvability reductions, the image and conjugation data, extraction of a shorter representation and the hypotheses on the odd-indexed planes. In particular, constructing these data from a projective representation of a concrete braid group remains open in this formalization.

## Sphere and fixed component

[Sphere](lean/YauPositiveScal/Sphere.lean) proves `sphere_degree` using torsion-freeness, finite kernel and the exponent sum of the three-strand word. For `no_equivariant_injection` it proves the fixed-image identity, bounds the restricted kernel by a finite stabilizer, constructs the descended homomorphism, and contradicts the degree bound with the dimension equation.

`DiskData` supplies an embedded torsion-free group with exponent data and the transfer of a faithful restriction to `Occurs`. The groups and spaces are parameters. The quotient map, finite stabilizer and `component` hypothesis encode the Birman–Hilden quotient, the fixed-locus geometry, invariance of domain, dimension comparison and restriction to the invariant projective span. These hypotheses have not been instantiated for the actual Teichmüller and mapping class spaces.
