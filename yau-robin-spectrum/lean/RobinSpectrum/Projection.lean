module

public import RobinSpectrum.SmallGaps

/-! The two sides of the spectral cut, including the last mode in the lower block. -/

@[expose] public section
noncomputable section
namespace RobinSpectrum


open Filter Topology

/-- Squared Fourier coefficients of the corrected quasimode. The two mass
bounds follow from contractivity and the mode error in the transition set. -/
structure Test (e : ℕ → ℝ) (k : ℕ) (μ ε r : ℝ) where
  w : ℕ → ℝ
  positive : ∀ j, 0 ≤ w j
  left : Summable (fun j => if j ≤ k then w j else 0)
  right : Summable (fun j => if k < j then w j else 0)
  massL : ε/4 ≤ ∑' j, if j ≤ k then w j else 0
  massR : ε/4 ≤ ∑' j, if k < j then w j else 0
  summable : Summable (fun j => (e j-μ)^2 * w j)
  residual : ∑' j, (e j-μ)^2 * w j ≤ r^2

theorem mass_transfer {ε p l u δ : ℝ} (he : 0 < ε) (hl : ε ≤ p) (hu : p ≤ 1-ε)
    (err : δ ≤ Real.sqrt ε/2) (lo : Real.sqrt p ≤ l+δ)
    (hi : Real.sqrt (1-p) ≤ u+δ) : ε/4 ≤ l^2 ∧ ε/4 ≤ u^2 := by
  have h : ∀ x : ℝ, Real.sqrt ε ≤ x+δ → ε/4 ≤ x^2 := by
    intro x hx
    have hb : Real.sqrt ε/2 ≤ x := by linarith
    nlinarith [Real.sq_sqrt he.le, Real.sqrt_nonneg ε]
  exact ⟨h l ((Real.sqrt_le_sqrt hl).trans lo),
    h u ((Real.sqrt_le_sqrt (by linarith : ε ≤ 1-p)).trans hi)⟩

theorem two_indices {e : ℕ → ℝ} (ord : Monotone e) {k : ℕ} {μ ε r : ℝ}
    (he : 0 < ε) (hr : 0 ≤ r) (T : Test e k μ ε r) :
    μ - 2*r/Real.sqrt ε ≤ e k ∧ e k ≤ e (k+1) ∧ e (k+1) ≤ μ + 2*r/Real.sqrt ε ∧
      e (k+1) - e k ≤ 4*r/Real.sqrt ε := by
  apply parseval_bracketing he hr (ord (Nat.le_succ k))
  · intro h
    let d := (μ - e k)^2
    have sub : ∀ j, d * (if j ≤ k then T.w j else 0) ≤ (e j-μ)^2 * T.w j := by
      intro j
      split
      · next hj =>
        apply mul_le_mul_of_nonneg_right _ (T.positive j)
        unfold d
        nlinarith [ord hj]
      · rw [mul_zero]
        exact mul_nonneg (sq_nonneg _) (T.positive j)
    have H := (T.left.mul_left d).tsum_le_tsum sub T.summable
    rw [tsum_mul_left] at H
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left T.massL (sq_nonneg _)).trans (H.trans T.residual)
  · intro h
    let d := (e (k+1) - μ)^2
    have sub : ∀ j, d * (if k < j then T.w j else 0) ≤ (e j-μ)^2 * T.w j := by
      intro j
      split
      · next hj =>
        apply mul_le_mul_of_nonneg_right _ (T.positive j)
        unfold d
        nlinarith [ord (Nat.succ_le_of_lt hj)]
      · rw [mul_zero]
        exact mul_nonneg (sq_nonneg _) (T.positive j)
    have H := (T.right.mul_left d).tsum_le_tsum sub T.summable
    rw [tsum_mul_left] at H
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left T.massR (sq_nonneg _)).trans (H.trans T.residual)

theorem slope_sum {C x y p q t : ℝ} (hc : 0 < C)
    (lo : 1-p ≤ C*x) (hi : 1-q ≤ C*y) (bessel : p+q ≤ 1)
    (slow : t ≤ 1/(4*C)) : 1/(2*C) ≤ x+y-2*t := by
  rw [div_le_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at slow
  linarith

/-- Only endpoint membership is needed, even for disconnected transition sets. -/
theorem window_diameter {S : Set ℝ} {F : ℝ → ℝ} {C B : ℝ} (hc : 0 < C) (hb : 0 ≤ B)
    (bound : ∀ t ∈ S, |F t| ≤ B)
    (reg : ∀ a ∈ S, ∀ b ∈ S, a < b → ContinuousOn F (Set.Icc a b) ∧
      ∀ t ∈ Set.Ioo a b, ∃ v, HasDerivAt F v t ∧ 1/(2*C) ≤ v) :
    Metric.diam S ≤ 4*C*B := by
  have step : ∀ a ∈ S, ∀ b ∈ S, a < b → b-a ≤ 4*C*B := by
    intro a ha b hb' ab
    have h := transition_width_bound ab hc (reg a ha b hb' ab).1 (reg a ha b hb' ab).2
      (bound a ha) (bound b hb')
    linarith
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro a ha b hb'
  rw [Real.dist_eq,abs_le]
  rcases lt_trichotomy a b with e|e|e
  · constructor <;> linarith [step a ha b hb' e]
  · rw [e,sub_self]
    exact ⟨neg_nonpos.mpr (by positivity),by positivity⟩
  · constructor <;> linarith [step b hb' a ha e]

end RobinSpectrum
