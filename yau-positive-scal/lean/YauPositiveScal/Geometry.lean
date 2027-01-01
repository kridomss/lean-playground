module

public import Playground.Comparison
public import Mathlib.Analysis.Quaternion

/-! Sections 2 and 3. Reference coefficients and uniform leafwise pinching. -/

@[expose] public section
noncomputable section
namespace YauPositiveScal


theorem quaternion_term (X v : Quaternion ℝ) :
    ‖X*v‖^2 = ‖X‖^2 * ‖v‖^2 := by rw [norm_mul,mul_pow]

theorem cap_denominator {δ t : ℝ} (hp : 0 < δ) (hs : δ < 1/2)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Real.sqrt 3 / 2 ≤ Real.sqrt (1-δ^2*t^2) := by
  have h : δ*t ≤ 1/2 := (mul_le_of_le_one_right hp.le ht').trans hs.le
  have h' : 3/4 ≤ 1-δ^2*t^2 := by nlinarith [mul_nonneg hp.le ht, mul_pow δ t 2]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    Real.sq_sqrt (show 0 ≤ 1-δ^2*t^2 by linarith), Real.sqrt_nonneg (1-δ^2*t^2)]

/-- c and s denote squared cosine and sine. t denotes the squared norm.
Use χ = 1 for cap leaves in A. -/
inductive Reference : ℝ → Prop
  | outsideA {c t : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      Reference (c+t)
  | outsideB {χ s t : ℝ} (hx : 0 ≤ χ) (hx' : χ ≤ 1) (hs : 0 ≤ s)
      (cut : χ = 0 ∨ s ≤ 1/2) (ht : 0 ≤ t) (ht' : t ≤ 1) : Reference (1-χ*s+χ*t)
  | cap {χ c : ℝ} (hx : 0 ≤ χ) (hx' : χ ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1) :
      Reference (1+χ*c)

theorem reference_bounds {a : ℝ} (h : Reference a) : 0 < a ∧ a ≤ 2 := by
  cases h with
  | outsideA => constructor <;> linarith
  | @outsideB χ s t hx hx' hs cut ht ht' =>
    have hst : χ*s ≤ 1/2 := by
      rcases cut with e|e
      · rw [e,zero_mul]; norm_num
      · exact (mul_le_of_le_one_left hs hx').trans e
    constructor <;> nlinarith [mul_nonneg hx ht, mul_nonneg hx hs]
  | cap hx hx' hc hc' => constructor <;> nlinarith

theorem round_curvature {a : ℝ} (h : Reference a) : 1/2 ≤ 1/a := by
  obtain ⟨hp,hs⟩ := reference_bounds h
  exact (le_div_iff₀ hp).mpr (by linarith)

def Pinched (η l u : ℝ) := 1/3 ≤ l ∧ (1-η)*u ≤ l

theorem leaf_comparison {a l u η : ℝ} (hp : 0 < η) (hs : η < 1) (ha : Reference a)
    (ord : l ≤ u) (lo : |l-1/a| < η/6) (hi : |u-1/a| < η/6) : Pinched η l u := by
  obtain ⟨hl,hr⟩ := Playground.pinch hp hs (by norm_num : (0:ℝ) < 1/2)
    (round_curvature ha) (l := l) (u := u) (by linarith [(abs_lt.mp lo).1])
    (by linarith [(abs_lt.mp hi).2]) ord
  exact ⟨by linarith,hr⟩

/-- A metric comes with the chosen stratification. The leaf label can be
reparametrized at each δ. Outside the cap both errors can be taken to be zero. -/
structure Family (G I : Type*) (strata : G → Prop) (lo hi : G → I → ℝ) where
  metric : ℝ → G
  coeff : ℝ → I → ℝ
  err : ℝ → I → ℝ
  C : ℝ
  nonneg : 0 ≤ C
  geometry : ∀ δ : ℝ, 0 < δ → δ < 1/2 → strata (metric δ) ∧
    ∀ i, Reference (coeff δ i) ∧ lo (metric δ) i ≤ hi (metric δ) i
  comparison : ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ i, |err δ i| ≤ C*δ
  continuity : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
    ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ i, |err δ i| < r →
      |lo (metric δ) i - 1/coeff δ i| < ε ∧ |hi (metric δ) i - 1/coeff δ i| < ε

theorem uniform_pinching {G I : Type*} {strata : G → Prop} {lo hi : G → I → ℝ}
    (H : Family G I strata lo hi) {η : ℝ} (hp : 0 < η) (hs : η < 1) :
    ∃ g, strata g ∧ ∀ i, Pinched η (lo g i) (hi g i) := by
  let D := fun δ i => max |lo (H.metric δ) i - 1/H.coeff δ i|
    |hi (H.metric δ) i - 1/H.coeff δ i|
  have normD (δ i) : |D δ i| = D δ i :=
    abs_of_nonneg ((abs_nonneg _).trans (le_max_left _ _))
  obtain ⟨δ,hδ,hδ',hb⟩ := Playground.common_tolerance (D := D) H.nonneg H.comparison
    (by
      intro ε he
      obtain ⟨r,hr,ht⟩ := H.continuity ε he
      refine ⟨r,hr,fun δ hd hd' i he' => ?_⟩
      rw [normD]
      exact max_lt_iff.mpr (ht δ hd hd' i he'))
    (show 0 < η/6 by positivity)
  obtain ⟨hg,ha⟩ := H.geometry δ hδ hδ'
  refine ⟨_,hg,fun i => ?_⟩
  have he := hb i
  rw [normD] at he
  exact leaf_comparison hp hs (ha i).1 (ha i).2 (max_lt_iff.mp he).1 (max_lt_iff.mp he).2

end YauPositiveScal
