module

public import YauSpectral.Profiles
public import YauSpectral.Insertion
public import YauSpectral.Projective

/-! Consequences for a metric class and for the projective case. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace YauSpectral

variable {M : Type*} [PseudoMetricSpace M]

/-- A patch at every background and the extra fixed-energy input of
complex dimension at least two. Distances are measured in one fixed
uniform metric on the space of metrics. -/
structure InsertionData (S : M → Levels) (g : M) where
  patch : Patch M
  base : patch.base = S g
  level : patch.level = S
  metric : Patch.Cofinal (patch.Close (fun _ : Unit => 0) (fun _ m => dist m g))
  tests : ∀ μ < patch.base 0, ∀ z : patch.Path,
    (∀ j, z.levels j 0 = μ) → Projection z.levels patch.base

theorem single_of_patches {S : M → Levels} (data : ∀ g, InsertionData S g) :
    Single S := by
  intro g μ hμ
  let d := data g
  have hμ' : μ < d.patch.base 0 := by rwa [d.base]
  obtain ⟨z,hz,he,hs⟩ := Patch.fixed_with_convergence hμ' (d.tests μ hμ') d.metric
  have e : z.levels = S ∘ z.metrics := funext fun j => congrFun d.level (z.metrics j)
  rw [e, d.base] at hs
  rw [e] at he
  refine ⟨z.metrics,Metric.tendsto_nhds.mpr ?_,he,hs⟩
  · intro ε heps
    exact (hz ()).eventually (gt_mem_nhds heps)

theorem finite_insertion_of_patches {S : M → Levels} (data : ∀ g, InsertionData S g)
    (g : M) (l : List ℝ) (hl : Below l (S g)) :
    ∃ h : ℕ → M, Tendsto h atTop (𝓝 g) ∧ ∀ k,
      Tendsto (fun j => S (h j) k) atTop (𝓝 (insertList l (S g) k)) :=
  finite_insertion (single_of_patches data) g l hl

/-- Both uses of mean-zero stability and the summed projective estimate.
The constants δ and C must be common to the class under consideration. -/
theorem stable_gap {s : Levels} {δ C K x n m d : ℝ} (hd : 0 < δ)
    (h : Localization s δ C x) (order : s 0 ≤ s 1) (hx : 0 ≤ x)
    (a b : ℝ) (modes : ∀ u v : ℝ, a*u+b*v = 0 → 0 ≤ s 0*u^2+s 1*v^2)
    (stable : 0 ≤ s 0*(1-2*x)+K*x) (hm : 0 < m)
    (summed : s 1 * (m/(m+1)) ≤ 4*n*d + K * (m/(m+1))) :
    gap s ≤ K + (4*n*(m+1)/m)*d + max (32*C/δ) (|K|/2) :=
  projective_gap hm summed (mean_zero_lower hd h order (stable_second order a b modes) hx stable)

end YauSpectral
