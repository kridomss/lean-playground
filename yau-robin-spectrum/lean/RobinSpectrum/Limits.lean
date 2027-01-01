module

public import RobinSpectrum.BranchMotion
public import Mathlib.Topology.Order.MonotoneConvergence

/-! The endpoint alternative from the integrated estimates for a continuous selection. -/

@[expose] public section
noncomputable section
namespace RobinSpectrum


open Filter Topology
variable {R : RobinLaplacian} {b : ℝ} {f : ℝ → ℝ}

/-- The Reilly estimate integrated on the positive tail supplies B. -/
theorem positive_end (h : Motion R) (hf : Branch R (Set.Ici b) f)
    (hm : MonotoneOn f (Set.Ici b)) {B : ℝ} (bound : ∀ x ≥ b, f x ≤ B) :
    ∃ j, Tendsto f atTop (𝓝 (R.D j)) := by
  let g := fun x => f (max x b)
  have mg : Monotone g := fun x y he => hm (le_max_right x b) (le_max_right y b)
    (max_le_max he le_rfl)
  have bg : BddAbove (Set.range g) := ⟨B,by
    rintro _ ⟨x,rfl⟩
    exact bound _ (le_max_right x b)⟩
  let L := ⨆ x, g x
  have lim : Tendsto f atTop (𝓝 L) := by
    apply (tendsto_atTop_ciSup mg bg).congr'
    filter_upwards [eventually_ge_atTop b] with x hx
    simp [g,max_eq_left hx]
  obtain ⟨N,hN⟩ := ((R.discrete b).eventually (eventually_gt_atTop B)).exists
  suffices ∃ j, L = R.D j by
    obtain ⟨j,e⟩ := this
    exact ⟨j,e ▸ lim⟩
  by_contra! bad
  have avoid : ∀ᶠ x in atTop, ∀ i : Fin N, f x ≠ R.eig x i := by
    apply eventually_all.mpr
    intro i
    rcases lt_or_gt_of_ne (bad i) with e|e
    · exact (lim.eventually_lt (h.pos i) e).mono fun _ p => p.ne
    · exact ((h.pos i).eventually_lt lim e).mono fun _ p => p.ne'
  obtain ⟨x,hx,he⟩ := ((eventually_ge_atTop b).and avoid).exists
  obtain ⟨j,hj⟩ := hf.2 x hx
  by_cases small : j < N
  · exact he ⟨j,small⟩ hj
  have hu : R.eig b N ≤ R.eig x j :=
    (R.ordered b (le_of_not_gt small)).trans ((h.strict j).monotone hx)
  exact hN.not_ge (hu.trans (hj.symm.le.trans (bound x hx)))

/-- Off the Dirichlet spectrum the resolvent bound supplies uniform
growth after integration. This excludes finite off-spectrum limits. -/
theorem negative_end (h : Motion R) (hf : Branch R (Set.Iic b) f)
    (hm : MonotoneOn f (Set.Iic b))
    (growth : ∀ L, Tendsto f atBot (𝓝 L) → (∀ j, L ≠ R.D j) →
      ∃ A c : ℝ, 0 < c ∧ ∀ t ≤ A, c*(A-t) ≤ f A - f t) :
    Tendsto f atBot atBot ∨
    ∃ j, Tendsto f atBot (𝓝 (R.D j)) ∧
      ∃ a : ℕ → ℝ, Tendsto a atTop atBot ∧
        ∀ᶠ k in atTop, a k ≤ b ∧ R.eig (a k) k = f (a k) ∧ f (a k) = R.eig (a k) (k+1) := by
  let g := fun t => f (min t b)
  have mg : Monotone g := fun x y he => hm (min_le_right x b) (min_le_right y b)
    (min_le_min he le_rfl)
  by_cases low : BddBelow (Set.range g)
  · right
    let L := ⨅ t, g t
    have lim : Tendsto f atBot (𝓝 L) := by
      apply (tendsto_atBot_ciInf mg low).congr'
      filter_upwards [eventually_le_atBot b] with t ht
      simp [g,min_eq_left ht]
    have dir : ∃ j, L = R.D j := by
      by_contra! bad
      obtain ⟨A,c,hc,H⟩ := growth L lim bad
      obtain ⟨t,ht,hb,hl⟩ := ((eventually_le_atBot A).and
        ((eventually_le_atBot (A-(f A-L+2)/c)).and
          (lim.eventually (Ioi_mem_nhds (by linarith : L-1 < L))))).exists
      have he := (div_le_iff₀ hc).mp (show (f A-L+2)/c ≤ A-t by linarith)
      change L-1 < f t at hl
      linarith [H t ht]
    obtain ⟨j,hj⟩ := dir
    exact ⟨j,hj ▸ lim,crossing_sequence h hf hm lim⟩
  · left
    apply tendsto_atBot.mpr
    intro C
    have ex : ∃ x, g x < C := by
      by_contra! bad
      exact low ⟨C,by rintro _ ⟨x,rfl⟩; exact bad x⟩
    obtain ⟨x,hx⟩ := ex
    filter_upwards [eventually_le_atBot (min x b)] with t ht
    exact (hm (ht.trans (min_le_right _ _)) (min_le_right x b) ht).trans hx.le

end RobinSpectrum
