module

public import RobinSpectrum.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Motion in the Robin parameter and exact coincidences on the negative half-line. -/

@[expose] public section
noncomputable section
namespace RobinSpectrum

open Filter Topology

theorem deriv_div_alpha_nonpos
    {lam : ℝ → ℝ} {α lam' gradNormSq : ℝ}
    (hα : 0 < α)
    (hderiv : HasDerivAt lam lam' α)
    (henergy : gradNormSq + α * lam' = lam α)
    (hgrad : 0 ≤ gradNormSq) :
    HasDerivAt (fun t => lam t / t) (-gradNormSq / α ^ 2) α ∧
    -gradNormSq / α ^ 2 ≤ 0 := by
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have hq : HasDerivAt (fun t => lam t / t) ((lam' * α - lam α * 1) / α ^ 2) α :=
    hderiv.div (hasDerivAt_id' α) hα_ne
  have heq : (lam' * α - lam α * 1) / α ^ 2 = -gradNormSq / α ^ 2 := by
    congr 1
    linarith
  rw [heq] at hq
  refine ⟨hq, ?_⟩
  apply div_nonpos_of_nonpos_of_nonneg
  · linarith
  · positivity

theorem exists_coincidence_on_Icc
    {a b : ℝ} (hab : a ≤ b)
    {lam lam_k lam_k1 : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Icc a b))
    (hlam_k : ContinuousOn lam_k (Set.Icc a b))
    (hlam_k1 : ContinuousOn lam_k1 (Set.Icc a b))
    (hord : ∀ α ∈ Set.Icc a b, lam_k α ≤ lam_k1 α)
    (hspec : ∀ α ∈ Set.Icc a b, lam α ≤ lam_k α ∨ lam_k1 α ≤ lam α)
    (hright : lam b ≤ lam_k b)
    (hleft : lam_k1 a ≤ lam a) :
    ∃ α ∈ Set.Icc a b, lam_k α = lam α ∧ lam α = lam_k1 α := by
  let F := fun t => lam_k t + lam_k1 t - 2 * lam t
  have hc : ContinuousOn F (Set.Icc a b) :=
    (hlam_k.add hlam_k1).sub (continuousOn_const.mul hlam)
  have ha : F a ≤ 0 := by
    unfold F
    linarith [hord a (Set.left_mem_Icc.mpr hab)]
  have hb : 0 ≤ F b := by
    unfold F
    linarith [hord b (Set.right_mem_Icc.mpr hab)]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab hc (show (0:ℝ) ∈ Set.Icc (F a) (F b) from ⟨ha,hb⟩)
  unfold F at he
  have ho := hord t ht
  refine ⟨t,ht,?_⟩
  rcases hspec t ht with h|h <;> constructor <;> linarith

theorem eigenvalue_dichotomy
    {eigs : ℕ → ℝ} (hmono : Monotone eigs) {x : ℝ} (hx : ∃ j : ℕ, x = eigs j) (k : ℕ) :
    x ≤ eigs k ∨ eigs (k + 1) ≤ x := by
  obtain ⟨j, rfl⟩ := hx
  rcases le_or_gt j k with hle | hgt
  · exact Or.inl (hmono hle)
  · exact Or.inr (hmono (Nat.succ_le_of_lt hgt))

variable {R : RobinLaplacian}
theorem finite_limit_forces_coincidence
    {α₀ L : ℝ} {lam : ℝ → ℝ}
    (hP41 : Motion R)
    (hbranch : Branch R (Set.Iic α₀) lam)
    (hlim : Filter.Tendsto lam Filter.atBot (nhds L))
    {k : ℕ} (hk_top : lam α₀ ≤ R.eig α₀ k) :
    ∃ α ≤ α₀, R.eig α k = lam α ∧ lam α = R.eig α (k + 1) := by
  have hlam_ev : ∀ᶠ α in Filter.atBot, L - 1 ≤ lam α := by
    have hmem : Set.Ici (L - 1) ∈ nhds L := Ici_mem_nhds (by linarith)
    exact hlim.eventually hmem
  have hk1_ev : ∀ᶠ α in Filter.atBot, R.eig α (k + 1) ≤ L - 1 :=
    (hP41.neg (k + 1)).eventually (Filter.eventually_le_atBot (L - 1))
  have hle_ev : ∀ᶠ α in Filter.atBot, α ≤ α₀ := Filter.eventually_le_atBot α₀
  obtain ⟨a, ha_le, hlam_a, hk1_a⟩ := (hle_ev.and (hlam_ev.and hk1_ev)).exists
  have hleft : R.eig a (k + 1) ≤ lam a := le_trans hk1_a hlam_a
  have hIcc_sub : Set.Icc a α₀ ⊆ Set.Iic α₀ := fun _ hx => hx.2
  obtain ⟨α, hαI, h1, h2⟩ := exists_coincidence_on_Icc ha_le
    (hbranch.1.mono hIcc_sub)
    (hP41.cont k).continuousOn
    (hP41.cont (k + 1)).continuousOn
    (fun t _ => R.ordered t (Nat.le_succ k))
    (fun t ht => eigenvalue_dichotomy (R.ordered t) (hbranch.2 t (hIcc_sub ht)) k)
    hk_top
    hleft
  exact ⟨α, hαI.2, h1, h2⟩

/-- Every high index has a crossing. Any chosen witnesses on the half-line
escape to the left, by discreteness at each fixed parameter. -/
theorem crossing_sequence (h : Motion R) {b L : ℝ} {f : ℝ → ℝ}
    (hf : Branch R (Set.Iic b) f) (hm : MonotoneOn f (Set.Iic b))
    (hl : Tendsto f atBot (𝓝 L)) :
    ∃ a : ℕ → ℝ, Tendsto a atTop atBot ∧
      ∀ᶠ k in atTop, a k ≤ b ∧ R.eig (a k) k = f (a k) ∧ f (a k) = R.eig (a k) (k+1) := by
  have hex : ∀ k, ∃ t, f b ≤ R.eig b k →
      t ≤ b ∧ R.eig t k = f t ∧ f t = R.eig t (k+1) := by
    intro k
    by_cases e : f b ≤ R.eig b k
    · obtain ⟨t,ht⟩ := finite_limit_forces_coincidence h hf hl e
      exact ⟨t,fun _ => ht⟩
    · exact ⟨b,fun H => (e H).elim⟩
  choose a ha using hex
  have ev := ((R.discrete b).eventually (eventually_ge_atTop (f b))).mono ha
  refine ⟨a,tendsto_atBot.mpr (fun c => ?_),ev⟩
  filter_upwards [ev,(R.discrete c).eventually (eventually_gt_atTop (f b))] with k hk hc
  by_contra! bad
  have h₁ : R.eig c k < R.eig (a k) k := h.strict k bad
  have h₂ : f (a k) ≤ f b := hm hk.1 le_rfl hk.1
  exact hc.not_ge (h₁.le.trans (hk.2.1.le.trans h₂))

theorem no_finite_return (h : Motion R) (hs : ∀ t, StrictMono (R.eig t))
    {b L : ℝ} {f : ℝ → ℝ} (hf : Branch R (Set.Iic b) f) (hl : Tendsto f atBot (𝓝 L)) :
    False := by
  obtain ⟨k,hk⟩ := ((R.discrete b).eventually (eventually_ge_atTop (f b))).exists
  obtain ⟨t,_,h₁,h₂⟩ := finite_limit_forces_coincidence h hf hl hk
  exact (hs t (Nat.lt_succ_self k)).ne (h₁.trans h₂)

end RobinSpectrum
