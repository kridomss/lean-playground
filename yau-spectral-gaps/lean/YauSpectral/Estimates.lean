module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section
open Filter Topology
namespace Playground

theorem tendsto_zero_of_abs_bound {α : Type*} {l : Filter α} {u e : α → ℝ}
    (lim : Tendsto e l (𝓝 0)) (h : ∀ᶠ j in l, |u j| ≤ e j) : Tendsto u l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using lim.neg : Tendsto (fun j => -e j) l (𝓝 0)) lim
    (h.mono fun _ b => (abs_le.mp b).1) (h.mono fun _ b => (abs_le.mp b).2)

/-- A linear constraint on the first two modes always has a nonzero solution. -/
theorem two_modes (a b : ℝ) :
    ∃ x y : ℝ, 0 < x^2 + y^2 ∧ a*x + b*y = 0 := by
  by_cases ha : a = 0
  · exact ⟨1, 0, by norm_num, by simp [ha]⟩
  exact ⟨b, -a, by nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b], by ring⟩

end Playground
