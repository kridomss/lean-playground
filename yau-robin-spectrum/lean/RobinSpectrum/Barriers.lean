module

public import RobinSpectrum.Basic

/-! Comparison with the two moving error bounds for a finite return. -/

@[expose] public section
noncomputable section
namespace RobinSpectrum

open Filter Topology

/-- Growth after integrating the derivative estimate on an excursion.
Only interior points must have the indicated sign. -/
def Excursion (f : ℝ → ℝ) (b c : ℝ) (P : ℝ → Prop) :=
  ∀ x y, x < y → y ≤ b → (∀ t ∈ Set.Ioo x y, P (f t)) → c*(y-x) ≤ f y - f x

theorem below_impossible {f : ℝ → ℝ} {b c : ℝ} (hc : 0 < c)
    (cont : ContinuousOn f (Set.Iic b)) (lim : Tendsto f atBot (𝓝 0))
    (growth : Excursion f b c (fun y => y < 0)) {x : ℝ} (hx : x ≤ b) : 0 ≤ f x := by
  by_contra! bad
  obtain ⟨a,ha,he⟩ := ((eventually_lt_atBot x).and (lim.eventually (Ioi_mem_nhds bad))).exists
  change f x < f a at he
  have neg : ∀ t ∈ Set.Ioo a x, f t < 0 := by
    intro t ht
    by_contra! ht'
    have hh : ContinuousOn f (Set.Icc t x) := cont.mono (fun _ hy => hy.2.trans hx)
    have compact : IsCompact (Set.Icc t x ∩ f ⁻¹' Set.Ici 0) :=
      isCompact_Icc.of_isClosed_subset (hh.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) Set.inter_subset_left
    obtain ⟨y,hy,hymax⟩ := compact.exists_isGreatest ⟨t,⟨le_rfl,ht.2.le⟩,ht'⟩
    have h₁ : 0 ≤ f y := hy.2
    have h₂ : y < x := lt_of_le_of_ne hy.1.2 (by intro e; subst y; linarith)
    have h₃ := growth y x h₂ hx (by
      intro s hs
      exact lt_of_not_ge fun H => hs.1.not_ge
        (hymax (show s ∈ Set.Icc t x ∩ f ⁻¹' Set.Ici 0 from
          ⟨⟨hy.1.1.trans hs.1.le,hs.2.le⟩,H⟩)))
    linarith [mul_pos hc (sub_pos.mpr h₂)]
  linarith [growth a x ha hx neg,mul_pos hc (sub_pos.mpr ha)]

theorem above_eventually_impossible {f : ℝ → ℝ} {b c : ℝ} (hc : 0 < c)
    (cont : ContinuousOn f (Set.Iic b))
    (growth : Excursion f b c (fun y => 0 < y)) : ∀ᶠ x in atBot, f x ≤ 0 := by
  filter_upwards [eventually_lt_atBot b,eventually_le_atBot (b-f b/c)] with x hx hb
  by_contra! bad
  have pos : ∀ t ∈ Set.Ioo x b, 0 < f t := by
    intro t ht
    by_contra! ht'
    have hh : ContinuousOn f (Set.Icc x t) := cont.mono (fun _ hy => hy.2.trans ht.2.le)
    have compact : IsCompact (Set.Icc x t ∩ f ⁻¹' Set.Iic 0) :=
      isCompact_Icc.of_isClosed_subset (hh.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) Set.inter_subset_left
    obtain ⟨y,hy,hymin⟩ := compact.exists_isLeast ⟨t,⟨ht.1.le,le_rfl⟩,ht'⟩
    have h₁ : f y ≤ 0 := hy.2
    have h₂ : x < y := lt_of_le_of_ne hy.1.1 (by intro e; subst y; linarith)
    have h₃ := growth x y h₂ (hy.1.2.trans ht.2.le) (by
      intro s hs
      exact lt_of_not_ge fun H => hs.2.not_ge
        (hymin (show s ∈ Set.Icc x t ∩ f ⁻¹' Set.Iic 0 from
          ⟨⟨hs.1.le,hs.2.le.trans hy.1.2⟩,H⟩)))
    linarith [mul_pos hc (sub_pos.mpr h₂)]
  have low := (div_le_iff₀ hc).mp (show f b/c ≤ b-x by linarith)
  linarith [growth x b hx le_rfl pos]

theorem finite_return_expansion {f μ r : ℝ → ℝ} {b c : ℝ} (hc : 0 < c)
    (cl : ContinuousOn (fun t => f t - (μ t-r t)) (Set.Iic b))
    (cu : ContinuousOn (fun t => f t - (μ t+r t)) (Set.Iic b))
    (lim : Tendsto (fun t => f t - (μ t-r t)) atBot (𝓝 0))
    (lo : Excursion (fun t => f t - (μ t-r t)) b c (fun y => y < 0))
    (hi : Excursion (fun t => f t - (μ t+r t)) b c (fun y => 0 < y)) :
    ∀ᶠ t in atBot, |f t-μ t| ≤ r t := by
  filter_upwards [eventually_le_atBot b,above_eventually_impossible hc cu hi] with t ht he
  have e := below_impossible hc cl lim lo ht
  rw [abs_le]
  constructor <;> linarith

end RobinSpectrum
