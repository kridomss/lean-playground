module

public import YauSpectral.Local

/-! Section 6. A projective comparison and a quantitative mean-zero argument. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace YauSpectral

/-- Normalize by volume and write d for the ratio of the two intersection
numbers. The input is the sum of the component Rayleigh inequalities. -/
theorem projective_second {second potential d n m : ℝ} (hm : 0 < m)
    (summed : second * (m/(m+1)) ≤ 4*n*d + potential * (m/(m+1))) :
    second ≤ potential + (4*n*(m+1)/m)*d := by
  apply le_of_mul_le_mul_right _ (show 0 < m/(m+1) by positivity)
  apply summed.trans
  apply le_of_eq
  field_simp
  ring

theorem projective_gap {s : Levels} {potential d n m B : ℝ} (hm : 0 < m)
    (summed : s 1 * (m/(m+1)) ≤ 4*n*d + potential * (m/(m+1)))
    (lower : -B ≤ s 0) : gap s ≤ potential + (4*n*(m+1)/m)*d + B := by
  unfold gap
  linarith [projective_second hm summed]

/-- Mean-zero stability restricted to the span of the first two eigenfunctions. -/
theorem stable_second {s : Levels} (order : s 0 ≤ s 1) (a b : ℝ)
    (stable : ∀ x y : ℝ, a*x+b*y = 0 → 0 ≤ s 0*x^2+s 1*y^2) :
    0 ≤ s 1 := by
  obtain ⟨x,y,hxy,h⟩ := two_modes a b
  apply nonneg_of_mul_nonneg_left _ hxy
  linarith [stable x y h, mul_le_mul_of_nonneg_right order (sq_nonneg x)]

/-- A finite cover gives one small ball with u²-mass at least δ.
For a cutoff equal to one there and zero outside a slightly larger ball,
v is its variance under u², a its average and w the mass outside.
The larger ball has volume at most 1/16 of the total. Cauchy--Schwarz
then bounds x = (∫u)²/Vol by 1/8 + 2w. -/
structure Localization (s : Levels) (δ C x : ℝ) where
  a : ℝ
  v : ℝ
  w : ℝ
  outside : 0 ≤ w
  small : δ ≤ 1
  variance : δ*(1-a)^2 + w*a^2 ≤ v
  variance_bound : gap s * v ≤ C
  cauchy : x ≤ 1/8 + 2*w
  probability : w ≤ 1

theorem Localization.variance_lower {s : Levels} {δ C x : ℝ}
    (h : Localization s δ C x) (hd : 0 < δ) :
    δ*h.w ≤ 2*h.v := by
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd.le h.probability)
    (sq_nonneg (1-h.a))
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left h.outside h.small)
    (sq_nonneg h.a)
  have h₃ := mul_nonneg (mul_nonneg hd.le h.outside) (sq_nonneg (1-2*h.a))
  linarith [h.variance]

/-- A quantitative alternative to extracting a weak limit of u².
K is c times the average scalar curvature, constant in the class. -/
theorem mean_zero_lower {s : Levels} {δ C K x : ℝ} (hd : 0 < δ)
    (h : Localization s δ C x) (order : s 0 ≤ s 1) (hs : 0 ≤ s 1) (hx : 0 ≤ x)
    (stable : 0 ≤ s 0*(1-2*x)+K*x) :
    -max (32*C/δ) (|K|/2) ≤ s 0 := by
  by_cases small : x ≤ 1/4
  · have hm : K*x ≤ |K|/4 := by
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self K) hx,
        mul_le_mul_of_nonneg_left small (abs_nonneg K)]
    have hb : -(|K|/2) ≤ s 0 := by
      by_contra! bad
      have hneg : s 0 ≤ 0 := by linarith [abs_nonneg K]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg (sub_nonneg.mpr small)]
    exact (neg_le_neg (le_max_right _ _)).trans hb
  · have hw : 1/16 ≤ h.w := by linarith [h.cauchy]
    have hv : δ/32 ≤ h.v := by
      linarith [h.variance_lower hd, mul_le_mul_of_nonneg_left hw hd.le]
    apply (neg_le_neg (le_max_left _ _)).trans
    rw [neg_le, le_div_iff₀ hd]
    have hg : 0 ≤ gap s := sub_nonneg.mpr order
    have ht := (mul_le_mul_of_nonneg_left hv hg).trans h.variance_bound
    unfold gap at ht
    linarith [mul_nonneg hs hd.le]

end YauSpectral
