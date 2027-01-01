module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

public section
open Filter Topology
namespace Playground

/-- Generic `O((x - x₀)²)` derivative-zero criterion. -/
lemma hasDerivAt_zero_of_sq_bound {g : ℝ → ℝ} {x₀ C : ℝ} (hg₀ : g x₀ = 0)
    (hC : 0 ≤ C) (hb : ∀ x, |g x| ≤ C * |x - x₀| ^ 2) :
    HasDerivAt g 0 x₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨ε / (C + 1), by positivity, ?_⟩
  intro t ht0 ht
  rw [dist_zero_right] at ht ⊢
  rw [Real.norm_eq_abs, smul_eq_mul, hg₀, sub_zero, abs_mul, abs_inv]
  have ht_ne : t ≠ 0 := by simpa using ht0
  have hbt := hb (x₀ + t)
  rw [add_sub_cancel_left] at hbt
  calc |t|⁻¹ * |g (x₀ + t)|
      ≤ |t|⁻¹ * (C * |t| ^ 2) := mul_le_mul_of_nonneg_left hbt (inv_nonneg.mpr (abs_nonneg t))
    _ = C * |t| := by
        have ht_pos : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
        field_simp
    _ < (C + 1) * (ε / (C + 1)) := by
        have hlt : |t| < ε / (C + 1) := by simpa [Real.norm_eq_abs] using ht
        nlinarith [abs_pos.mpr ht_ne]
    _ = ε := by field_simp

lemma continuousAt_zero_of_sq_bound {g : ℝ → ℝ} {x₀ C : ℝ} (hg₀ : g x₀ = 0)
    (hC : 0 ≤ C) (hb : ∀ x, |g x| ≤ C * |x - x₀| ^ 2) :
    ContinuousAt g x₀ :=
  (hasDerivAt_zero_of_sq_bound hg₀ hC hb).continuousAt

end Playground
