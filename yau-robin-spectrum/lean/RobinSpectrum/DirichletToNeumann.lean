module

public import RobinSpectrum.BranchMotion

/-! Inverse Robin curves and their one-sided limits at a Dirichlet level. -/

@[expose] public section
noncomputable section
namespace RobinSpectrum

open Filter Topology

theorem constant_index_on_Ioo
    {a b : ℝ} (hab : a < b)
    (ι : ℝ → ℕ)
    (hloc : ∀ Λ ∈ Set.Ioo a b, ∃ U ∈ 𝓝 Λ, ∀ Λ' ∈ U ∩ Set.Ioo a b, ι Λ' = ι Λ) :
    ∃ k : ℕ, ∀ Λ ∈ Set.Ioo a b, ι Λ = k := by
  have hne : (Set.Ioo a b).Nonempty := Set.nonempty_Ioo.mpr hab
  obtain ⟨Λ₀, hΛ₀⟩ := hne
  refine ⟨ι Λ₀, ?_⟩
  let S : Set ℝ := {Λ ∈ Set.Ioo a b | ι Λ = ι Λ₀}
  let T : Set ℝ := {Λ ∈ Set.Ioo a b | ι Λ ≠ ι Λ₀}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro Λ ⟨hΛI, hΛeq⟩
    obtain ⟨U, hU, hUeq⟩ := hloc Λ hΛI
    filter_upwards [hU, isOpen_Ioo.mem_nhds hΛI] with x hxU hxI
    exact ⟨hxI, (hUeq x ⟨hxU, hxI⟩).trans hΛeq⟩
  have hT_open : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro Λ ⟨hΛI, hΛne⟩
    obtain ⟨U, hU, hUeq⟩ := hloc Λ hΛI
    filter_upwards [hU, isOpen_Ioo.mem_nhds hΛI] with x hxU hxI
    refine ⟨hxI, ?_⟩
    rw [hUeq x ⟨hxU, hxI⟩]
    exact hΛne
  have hcover : Set.Ioo a b ⊆ S ∪ T := by
    intro Λ hΛ
    by_cases h : ι Λ = ι Λ₀
    · exact Or.inl ⟨hΛ, h⟩
    · exact Or.inr ⟨hΛ, h⟩
  have hdisj : Disjoint S T := Set.disjoint_left.mpr (fun _ hS hT => hT.2 hS.2)
  have hconn : IsPreconnected (Set.Ioo a b) := isPreconnected_Ioo
  have hS_ne : (Set.Ioo a b ∩ S).Nonempty := ⟨Λ₀, hΛ₀, hΛ₀, rfl⟩
  intro Λ hΛ
  by_contra hne_k
  have hT_ne : (Set.Ioo a b ∩ T).Nonempty := ⟨Λ, hΛ, hΛ, hne_k⟩
  have hinter := hconn S T hS_open hT_open hcover hS_ne hT_ne
  obtain ⟨x, _, hxS, hxT⟩ := hinter
  exact Set.disjoint_left.mp hdisj hxS hxT

variable {R : RobinLaplacian}

def inverse (R : RobinLaplacian) (k : ℕ) : ℝ → ℝ :=
  Function.invFun fun a => R.eig a k

theorem inverse_eq (h : Motion R) {k : ℕ} {x : ℝ} (hx : x < R.D k) :
    R.eig (inverse R k x) k = x := by
  obtain ⟨b,hb⟩ := ((h.pos k).eventually (Ioi_mem_nhds hx)).exists
  obtain ⟨a,ha,he⟩ := ((eventually_le_atBot b).and
    ((h.neg k).eventually (eventually_le_atBot x))).exists
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc ha (h.cont k).continuousOn
    (show x ∈ Set.Icc (R.eig a k) (R.eig b k) from ⟨he,le_of_lt hb⟩)
  exact Function.invFun_eq (f := fun a => R.eig a k) ⟨t,ht⟩

theorem inverse_mono (h : Motion R) (k : ℕ) :
    StrictMonoOn (inverse R k) (Set.Iio (R.D k)) := by
  intro x hx y hy xy
  apply (h.strict k).lt_iff_lt.mp
  exact (inverse_eq h hx).trans_lt (xy.trans_eq (inverse_eq h hy).symm)

theorem inverse_cont (h : Motion R) {k : ℕ} {x : ℝ} (hx : x < R.D k) :
    ContinuousAt (inverse R k) x := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have h₁ : R.eig a k < x := (h.strict k ha).trans_eq (inverse_eq h hx)
    filter_upwards [Ioi_mem_nhds h₁,Iio_mem_nhds hx] with y hy hdy
    apply (h.strict k).lt_iff_lt.mp
    exact lt_of_lt_of_eq hy (inverse_eq h hdy).symm
  · intro a ha
    have h₁ : x < R.eig a k := (inverse_eq h hx).symm.trans_lt (h.strict k ha)
    filter_upwards [Iio_mem_nhds h₁,Iio_mem_nhds hx] with y hy hdy
    apply (h.strict k).lt_iff_lt.mp
    exact (inverse_eq h hdy).trans_lt hy

theorem left_pole (h : Motion R) (j : ℕ) :
    Tendsto (fun x => -inverse R j x) (𝓝[<] (R.D j)) atBot := by
  apply tendsto_atBot.mpr
  intro a
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (h.below (-a) j)),
    self_mem_nhdsWithin] with x hx hdx
  apply neg_le.mpr
  apply (h.strict j).le_iff_le.mp
  exact le_trans (le_of_lt hx) (inverse_eq h hdx).symm.le

/-- At any interior energy, two neighboring strict gaps trap the index
of an arbitrary continuous choice. No continuity of the index is assumed. -/
theorem local_index (h : Motion R) (hs : ∀ a, StrictMono (R.eig a))
    {I : Set ℝ} (ho : IsOpen I) {σ : ℝ → ℝ} (hc : ContinuousOn σ I)
    (i : ℝ → ℕ) (hi : ∀ x ∈ I, R.eig (-σ x) (i x) = x) (x : ℝ) (hx : x ∈ I) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U ∩ I, i y = i x := by
  have H (k : ℕ) : ContinuousAt (fun y => R.eig (-σ y) k) x :=
    (h.cont k).continuousAt.comp (hc.continuousAt (ho.mem_nhds hx)).neg
  have hu : x < R.eig (-σ x) (i x+1) :=
    (hi x hx).symm.trans_lt (hs _ (Nat.lt_succ_self _))
  have up : ∀ᶠ y in 𝓝 x, y < R.eig (-σ y) (i x+1) :=
    tendsto_id.eventually_lt (H _).tendsto hu
  have low : ∀ᶠ y in 𝓝 x, 0 < i x → R.eig (-σ y) (i x-1) < y := by
    by_cases hp : 0 < i x
    · have hl : R.eig (-σ x) (i x-1) < x :=
        (hs _ (by omega : i x-1 < i x)).trans_eq (hi x hx)
      exact ((H _).tendsto.eventually_lt tendsto_id hl).mono fun _ hy _ => hy
    · exact Eventually.of_forall fun _ he => (hp he).elim
  refine ⟨_, (up.and low), ?_⟩
  rintro y ⟨⟨a,b⟩,hy⟩
  change y < R.eig (-σ y) (i x+1) at a
  change 0 < i x → R.eig (-σ y) (i x-1) < y at b
  rcases lt_trichotomy (i y) (i x) with e|e|e
  · exact ((b (by omega)).not_ge ((hi y hy).symm.le.trans (R.ordered _ (by omega)))).elim
  · exact e
  · exact (a.not_ge ((R.ordered _ (by omega : i x+1 ≤ i y)).trans (hi y hy).le)).elim

theorem right_limit (h : Motion R) (hs : ∀ a, StrictMono (R.eig a))
    {j : ℕ} {b : ℝ} (hb : R.D j < b) {σ : ℝ → ℝ}
    (hc : ContinuousOn σ (Set.Ioo (R.D j) b))
    (dual : ∀ x ∈ Set.Ioo (R.D j) b, ∃ i, R.eig (-σ x) i = x) :
    ∃ k, j < k ∧ (∀ x ∈ Set.Ioo (R.D j) b, σ x = -inverse R k x) ∧
      Tendsto σ (𝓝[>] (R.D j)) (𝓝 (-inverse R k (R.D j))) := by
  choose! i hi using dual
  obtain ⟨k,hk⟩ := constant_index_on_Ioo hb i (local_index h hs isOpen_Ioo hc i hi)
  have eq (x) (hx : x ∈ Set.Ioo (R.D j) b) : R.eig (-σ x) k = x := by
    rw [← hk x hx]
    exact hi x hx
  obtain ⟨x,hx⟩ := Set.nonempty_Ioo.mpr hb
  have gap : R.D j < R.D k := hx.1.trans ((eq x hx).symm.trans_lt (h.below _ _))
  have same (y) (hy : y ∈ Set.Ioo (R.D j) b) : σ y = -inverse R k y := by
    have e : inverse R k y = -σ y := by
      apply (h.strict k).injective
      exact (inverse_eq h ((eq y hy).symm.trans_lt (h.below _ _))).trans (eq y hy).symm
    rw [e,neg_neg]
  refine ⟨k,lt_of_not_ge (fun e => gap.not_ge (R.Dmono e)),same,?_⟩
  apply ((inverse_cont h gap).tendsto.neg.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (R.D j)))).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with y hy hby
  exact (same y ⟨hy,hby⟩).symm

end RobinSpectrum
