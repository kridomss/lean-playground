module

public import YauSpectral.Diagonal

/-! Convergence in a family of seminorms by taking the two scales in opposite orders. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace YauSpectral

namespace Patch
variable {M ι : Type*}

/-- For Hölder norms choose N after t. For subcritical curvature norms
choose a large frequency first, then shrink the ball. The predicate R can
control any finite initial segment of an exhaustion of the exponents. -/
theorem cofinal_fast {R : ℕ → ℝ → ℕ → Prop}
    (h : ∀ j, ∀ t ≥ (1:ℝ), ∀ᶠ N in atTop, R j t N) : Cofinal R := by
  intro j T
  obtain ⟨N,hn,hR⟩ := ((eventually_ge_atTop j).and (h j (max T 1) (le_max_right _ _))).exists
  exact ⟨_,N,le_max_left _ _,hn,hR⟩

theorem cofinal_slow {R : ℕ → ℝ → ℕ → Prop}
    (h : ∀ j, ∀ᶠ N in atTop, ∀ᶠ t in atTop, R j t N) : Cofinal R := by
  intro j T
  obtain ⟨N,hn,ht⟩ := ((eventually_ge_atTop j).and (h j)).exists
  obtain ⟨t,ht',hR⟩ := ((eventually_ge_atTop T).and ht).exists
  exact ⟨t,N,ht',hn,hR⟩

/-- Each index i enters the estimates from stage start i onwards. For
example, exhaust α < 1 by closed subintervals with right endpoint 1-err j.
The bound is uniform over amplitudes. -/
def Close (p : Patch M) (start : ι → ℕ) (loss : ι → M → ℝ)
    (j : ℕ) (t : ℝ) (N : ℕ) : Prop :=
  ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ i, start i ≤ j → |loss i (p.h t N a)| ≤ err j

variable {p : Patch M} {start : ι → ℕ} {loss : ι → M → ℝ}

theorem Path.converges (z : p.Path) (h : ∀ j, p.Close start loss j (z.t j) (z.N j))
    (i : ι) : Tendsto (loss i ∘ z.metrics) atTop (𝓝 0) := by
  have bound : ∀ᶠ j in atTop, |loss i (z.metrics j)| ≤ err j :=
    (eventually_ge_atTop (start i)).mono fun j hj => h j _ (z.valid j).2 i hj
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using err_zero.neg : Tendsto (fun j => -err j) atTop (𝓝 0)) err_zero
    (bound.mono fun _ h' => (abs_le.mp h').1) (bound.mono fun _ h' => (abs_le.mp h').2)

theorem escape_with_convergence (tests : p.EscapeTests) (h : Cofinal (p.Close start loss)) :
    ∃ z : p.Path, (∀ i, Tendsto (loss i ∘ z.metrics) atTop (𝓝 0)) ∧
      Escape z.levels p.base ∧ Tendsto (gap ∘ z.levels) atTop atTop := by
  obtain ⟨z,hz,he⟩ := p.escape tests h
  exact ⟨z,z.converges hz,he,he.gap_tendsto⟩

theorem fixed_with_convergence {μ : ℝ} (hμ : μ < p.base 0)
    (tests : ∀ z : p.Path, (∀ j, z.levels j 0 = μ) → Projection z.levels p.base)
    (h : Cofinal (p.Close start loss)) :
    ∃ z : p.Path, (∀ i, Tendsto (loss i ∘ z.metrics) atTop (𝓝 0)) ∧
      (∀ j, z.levels j 0 = μ) ∧ Shifted z.levels p.base := by
  obtain ⟨z,hz,he,hs⟩ := p.fixed hμ tests h
  exact ⟨z,z.converges hz,he,hs⟩

end Patch

end YauSpectral
