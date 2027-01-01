module

public import RobinSpectrum.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Sqrt

/-! Bounds for two prescribed indices and the variation of the projection. -/

@[expose] public section
noncomputable section
namespace RobinSpectrum

open Filter Topology

section ParsevalBracketing
theorem parseval_bracketing
    {ε R μN lam_k lam_k1 : ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R) (hord : lam_k ≤ lam_k1)
    (hlow : lam_k < μN → (ε / 4) * (μN - lam_k) ^ 2 ≤ R ^ 2)
    (hhigh : μN < lam_k1 → (ε / 4) * (lam_k1 - μN) ^ 2 ≤ R ^ 2) :
    μN - 2 * R / Real.sqrt ε ≤ lam_k ∧ lam_k ≤ lam_k1 ∧
    lam_k1 ≤ μN + 2 * R / Real.sqrt ε ∧
    lam_k1 - lam_k ≤ 4 * R / Real.sqrt ε := by
  have hsqε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hδ_nonneg : 0 ≤ 2 * R / Real.sqrt ε := by positivity
  have hlower : μN - 2 * R / Real.sqrt ε ≤ lam_k := by
    by_cases hlt : lam_k < μN
    · have h1 := hlow hlt
      have hpos : 0 ≤ μN - lam_k := by linarith
      have h2 : (Real.sqrt ε * (μN - lam_k)) ^ 2 ≤ (2 * R) ^ 2 := by
        calc
          (Real.sqrt ε * (μN - lam_k)) ^ 2
              = (Real.sqrt ε) ^ 2 * (μN - lam_k) ^ 2 := by ring
          _ = ε * (μN - lam_k) ^ 2 := by rw [Real.sq_sqrt (le_of_lt hε)]
          _ = 4 * ((ε / 4) * (μN - lam_k) ^ 2) := by ring
          _ ≤ 4 * R ^ 2 := by linarith
          _ = (2 * R) ^ 2 := by ring
      have h3 : Real.sqrt ε * (μN - lam_k) ≤ 2 * R := by
        nlinarith [mul_nonneg (le_of_lt hsqε) hpos]
      have h4 : μN - lam_k ≤ 2 * R / Real.sqrt ε := by
        rw [le_div_iff₀ hsqε]
        linarith
      linarith
    · push Not at hlt
      linarith
  have hupper : lam_k1 ≤ μN + 2 * R / Real.sqrt ε := by
    by_cases hlt : μN < lam_k1
    · have h1 := hhigh hlt
      have hpos : 0 ≤ lam_k1 - μN := by linarith
      have h2 : (Real.sqrt ε * (lam_k1 - μN)) ^ 2 ≤ (2 * R) ^ 2 := by
        calc
          (Real.sqrt ε * (lam_k1 - μN)) ^ 2
              = (Real.sqrt ε) ^ 2 * (lam_k1 - μN) ^ 2 := by ring
          _ = ε * (lam_k1 - μN) ^ 2 := by rw [Real.sq_sqrt (le_of_lt hε)]
          _ = 4 * ((ε / 4) * (lam_k1 - μN) ^ 2) := by ring
          _ ≤ 4 * R ^ 2 := by linarith
          _ = (2 * R) ^ 2 := by ring
      have h3 : Real.sqrt ε * (lam_k1 - μN) ≤ 2 * R := by
        nlinarith [mul_nonneg (le_of_lt hsqε) hpos]
      have h4 : lam_k1 - μN ≤ 2 * R / Real.sqrt ε := by
        rw [le_div_iff₀ hsqε]
        linarith
      linarith
    · push Not at hlt
      linarith
  refine ⟨hlower, hord, hupper, ?_⟩
  rw [show 4 * R / Real.sqrt ε = 2 * (2 * R / Real.sqrt ε) by ring]
  linarith
end ParsevalBracketing
section TransitionWidthAndCorollary51
theorem transition_width_bound
    {a b C Ba Bb : ℝ} (hab : a < b) (hC : 0 < C)
    {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Set.Icc a b))
    (hdiff : ∀ α ∈ Set.Ioo a b, ∃ F' : ℝ, HasDerivAt F F' α ∧ (1 / (2 * C)) ≤ F')
    (ha : |F a| ≤ Ba) (hb : |F b| ≤ Bb) :
    b - a ≤ 2 * C * (Ba + Bb) := by
  have hdiffOn : DifferentiableOn ℝ F (Set.Ioo a b) := fun α hα =>
    let ⟨_, hF', _⟩ := hdiff α hα
    hF'.differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_slope F hab hcont hdiffOn
  obtain ⟨F', hF', hF'_ge⟩ := hdiff c hc
  have heq : deriv F c = F' := hF'.deriv
  rw [heq] at hderiv_c
  have hslope_ge : 1 / (2 * C) ≤ (F b - F a) / (b - a) := by
    linarith
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hFb_Fa : F b - F a ≤ Ba + Bb := by
    have h1 := (abs_le.mp ha).1
    have h2 := (abs_le.mp hb).2
    linarith
  have hmul : (1 / (2 * C)) * (b - a) ≤ F b - F a := by
    exact (le_div_iff₀ hba_pos).mp hslope_ge
  have h2C_pos : 0 < 2 * C := by positivity
  have hstep : b - a ≤ (2 * C) * (F b - F a) := by
    have : (b - a) / (2 * C) ≤ F b - F a := by
      convert hmul using 1
      ring
    rw [mul_comm]
    exact (div_le_iff₀ h2C_pos).mp this
  nlinarith
theorem corollary_5_1_mvt_core
    {a b D : ℝ} (hab : a < b) (hD : 0 < D) (hwidth : b - a ≤ D)
    {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hfa : f a = 1 / 4) (hfb : f b = 3 / 4) :
    ∃ c ∈ Set.Ioo a b, 1 / (2 * D) ≤ |deriv f c| := by
  obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_slope f hab hcont hdiff
  refine ⟨c, hc, ?_⟩
  rw [hderiv_c, hfa, hfb]
  have hnum : (3 / 4 : ℝ) - 1 / 4 = 1 / 2 := by norm_num
  rw [hnum]
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hdiv_pos : 0 ≤ (1 / 2 : ℝ) / (b - a) := by positivity
  rw [abs_of_nonneg hdiv_pos]
  rw [div_le_div_iff₀ (by positivity) hba_pos]
  linarith
end TransitionWidthAndCorollary51

/-- The corrector cancels the final boundary term exactly at every order.
The coefficient of t^j in the conormal derivative is d j, with t = 1/α. -/
theorem boundary_cancellation (α : ℝ) (hne : α ≠ 0) (n : ℕ)
    (u d : ℕ → ℝ) (h0 : u 0 = 0) (rec : ∀ j < n, u (j+1) = -d j)
    (w : ℝ) (hw : w = -d n) :
    ∑ j ∈ Finset.range (n+1), (α⁻¹)^j * (d j + α * u j) + (α⁻¹)^(n+1) * (α*w) = 0 := by
  rw [hw,pow_succ,Finset.sum_range_succ]
  have h : ∑ j ∈ Finset.range n, (α⁻¹)^j * d j =
      -∑ j ∈ Finset.range (n+1), (α⁻¹)^j * (α*u j) := by
    rw [Finset.sum_range_succ',h0,mul_zero,mul_zero,add_zero,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [rec j (Finset.mem_range.mp hj),pow_succ]
    field_simp
  rw [Finset.sum_range_succ] at h
  simp only [mul_add,Finset.sum_add_distrib]
  rw [h]
  field_simp
  ring

theorem half_mass {p : ℕ → ℝ → ℝ}
    (cont : ∀ k, Continuous (p k)) (neg : ∀ k, Tendsto (p k) atBot (𝓝 0))
    (full : Tendsto (fun k => p k 0) atTop (𝓝 1)) :
    ∀ᶠ k in atTop, ∃ a < (0 : ℝ), p k a = 1/2 := by
  filter_upwards [full.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with k hk
  obtain ⟨a,ha,hm⟩ := ((eventually_le_atBot (0:ℝ)).and
    ((neg k).eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  change 1/2 < p k 0 at hk
  change p k a < 1/2 at hm
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc ha (cont k).continuousOn
    (show (1:ℝ)/2 ∈ Set.Icc (p k a) (p k 0) from ⟨hm.le,hk.le⟩)
  exact ⟨t,lt_of_le_of_ne ht.2 (by intro e; rw [e] at he; exact hk.ne he.symm),he⟩

end RobinSpectrum
