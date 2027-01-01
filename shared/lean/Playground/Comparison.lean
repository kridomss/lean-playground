module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Uniform perturbations and comparison with a constant reference value. -/

@[expose] public section
noncomputable section
namespace Playground

open Filter Topology

theorem pinch {l u t η b : ℝ} (hp : 0 < η) (hs : η < 1) (hb : 0 < b)
    (ht : b ≤ t) (lo : t - η*b/3 < l) (hi : u < t + η*b/3) (ord : l ≤ u) :
    2*b/3 < l ∧ (1-η)*u ≤ l := by
  have h : 2*b/3 < l := by nlinarith
  exact ⟨h, by nlinarith [mul_pos hp (sub_pos.mpr (h.trans_le ord))]⟩

/-- One scale works for the whole family, including noncompact index sets. -/
theorem common_scale {I : Type*} {E : ℝ → I → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (estimate : ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ i, |E δ i| ≤ C*δ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ ∀ i, |E δ i| < ε := by
  let δ := min (1/4:ℝ) (ε/(C+1))
  have hp : 0 < δ := by unfold δ; positivity
  have h₁ : δ < 1/2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h₂ : δ*(C+1) ≤ ε := (le_div_iff₀ (by positivity : 0 < C+1)).mp (min_le_right _ _)
  exact ⟨δ,hp,h₁,fun i => (estimate δ hp h₁ i).trans_lt (by linarith)⟩

/-- Transfer a uniform metric error through a common modulus of continuity. -/
theorem common_tolerance {I : Type*} {E D : ℝ → I → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (estimate : ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ i, |E δ i| ≤ C*δ)
    (transfer : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ i, |E δ i| < r → |D δ i| < ε)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ ∀ i, |D δ i| < ε := by
  obtain ⟨r,hr,h⟩ := transfer ε he
  obtain ⟨δ,hp,hs,hd⟩ := common_scale hc estimate hr
  exact ⟨δ,hp,hs,fun i => h δ hp hs i (hd i)⟩

end Playground
