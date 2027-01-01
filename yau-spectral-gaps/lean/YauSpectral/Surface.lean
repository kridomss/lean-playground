module

public import YauSpectral.Weights

/-! Annular construction in complex dimension one, Section 5. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace YauSpectral

def rate (j : ℕ) : ℝ := 3*((j+1 : ℝ)^3 + 1)

def outerRadius (j : ℕ) (T : ℝ) := 1 / Real.exp ((j+1 : ℝ)^3*T)

/-- Mass scale after multiplying the annular Rayleigh estimates by (j+1)²T. -/
def residual (j : ℕ) (T : ℝ) := (j+1 : ℝ)^2*T*outerRadius j T

theorem small_radius (j : ℕ) {T : ℝ} (ht : 0 ≤ T) :
    residual j T ≤ err j ∧ T*(outerRadius j T)^2 ≤ err j := by
  have h : 0 < (j+1:ℝ) := by positivity
  have hj : (1:ℝ) ≤ (j+1:ℝ)^2 := by nlinarith
  have hx : 1 ≤ Real.exp ((j+1:ℝ)^3*T) :=
    Real.one_le_exp (by positivity)
  have hρ : outerRadius j T ≤ 1 := by
    unfold outerRadius
    exact (div_le_one (Real.exp_pos _)).mpr hx
  have hp : 0 ≤ outerRadius j T := by unfold outerRadius; positivity
  have hr : residual j T ≤ err j := by
    unfold residual outerRadius err
    field_simp
    nlinarith [Real.add_one_le_exp ((j+1:ℝ)^3*T)]
  refine ⟨hr, le_trans ?_ hr⟩
  calc
    T*(outerRadius j T)^2 ≤ T*outerRadius j T :=
      mul_le_mul_of_nonneg_left (by nlinarith) ht
    _ ≤ residual j T := by
      unfold residual
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ht hj) hp

/-- The first two estimates are the cutoff energy and mass bounds in units
of 1/((j+1)² T). The third is the Rayleigh principle. -/
def AnnularTest (first C κ : ℝ) (j : ℕ) (T : ℝ) : Prop :=
  ∃ m q : ℝ, 0 < m ∧ m ≤ C*residual j T ∧
    q ≤ C*err j + C*residual j T - κ ∧ first*m ≤ q

theorem annular_escape {s : ℕ → Levels} {T : ℕ → ℝ} {C κ : ℝ}
    (hc : 0 ≤ C) (hk : 0 < κ) (ht : ∀ j, 0 ≤ T j)
    (tests : ∀ᶠ j in atTop, AnnularTest (s j 0) C κ j (T j)) :
    Tendsto (fun j => s j 0) atTop atBot := by
  apply tendsto_atBot.2
  intro b
  have lim : Tendsto (fun j => (2 + |b|)*C*err j) atTop (𝓝 0) := by
    simpa using err_zero.const_mul ((2+|b|)*C)
  filter_upwards [tests,lim.eventually (gt_mem_nhds hk)] with j test hsmall
  obtain ⟨m,q,hm,hb,hq,hr⟩ := test
  have hρ := mul_le_mul_of_nonneg_left (small_radius j (ht j)).1 hc
  have hb' := mul_le_mul_of_nonneg_left (hb.trans hρ) (abs_nonneg b)
  have hb'' := mul_le_mul_of_nonneg_right (neg_le_abs b) hm.le
  apply le_of_mul_le_mul_right _ hm
  linarith

/-- Numerical min--max witness on the zero disk-mean subspace. The
background L² norm is one, the Dirichlet energy is bounded by G+B. -/
def DiskTest (next base C B : ℝ) (j : ℕ) : Prop :=
  ∃ G m : ℝ, base ≤ G ∧ 0 < m ∧ |m-1| ≤ C*err j ∧
    G - C*err j*(G+B) ≤ next*m

theorem disk_shift {s : ℕ → Levels} {base : Levels} {C B : ℝ}
    (tests : ∀ k, ∀ᶠ j in atTop, DiskTest (s j (k+1)) (base k) C B j)
    (upper : Upper s base) : Shifted s base := by
  intro k
  refine tendsto_order.2 ⟨?_, upper k⟩
  intro b hb
  have lim : Tendsto (fun j => C*err j) atTop (𝓝 0) := by simpa using err_zero.const_mul C
  have hlim : Tendsto (fun j => (base k+B+|b|)*(C*err j)) atTop (𝓝 0) := by
    simpa using lim.const_mul (base k+B+|b|)
  filter_upwards [tests k,lim.eventually (gt_mem_nhds zero_lt_one),
    hlim.eventually (gt_mem_nhds (sub_pos.mpr hb))] with j test hs hsmall
  obtain ⟨G,m,hg,hm,hd,hq⟩ := test
  have h₁ := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hs.le : 0 ≤ 1-C*err j)
  have h₂ : b*(m-1) ≤ |b| *(C*err j) := by
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  apply lt_of_mul_lt_mul_right _ hm.le
  linarith

/-- Section 5 inputs valid along any widths satisfying the weight restriction.
Uniformly enlarged constants handle finitely many initial indices in the
integral and metric estimates. -/
def Widths (W : ℝ → ℝ) (T : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, (j+1:ℝ) ≤ T j ∧ W (Real.exp (rate j*T j)) ≤ T j

structure Surface (M : Type*) (W : ℝ → ℝ) where
  h : ℕ → ℝ → M
  level : M → Levels
  base : Levels
  I : M → ℝ
  J : M → ℝ
  d : M → ℝ
  C : ℝ
  B : ℝ
  κ : ℝ
  hc : 0 ≤ C
  hk : 0 < κ
  metric : ∀ T, Widths W T → ∀ j, |d (h j (T j))| ≤ C * err j
  integrals : ∀ T, Widths W T → ∀ j,
    let e := C*(T j * (outerRadius j (T j))^2 + err j)
    I (h j (T j)) ≤ B + e ∧ |J (h j (T j))| ≤ e
  cutoff : ∀ T, Widths W T → ∀ᶠ j in atTop, AnnularTest (level (h j (T j)) 0) C κ j (T j)
  disk : ∀ T, Widths W T → ∀ k, ∀ᶠ j in atTop, DiskTest (level (h j (T j)) (k+1)) (base k) C B j
  project : ∀ T, Widths W T → Tendsto (fun j => level (h j (T j)) 0) atTop atBot →
    Projection (fun j => level (h j (T j))) base

theorem surface_examples {M : Type*} {W : ℝ → ℝ}
    (hw : Weak W (fun x => Real.log (2+x))) (p : Surface M W) :
    ∃ u : ℕ → M, Escape (p.level ∘ u) p.base ∧ Tendsto (p.d ∘ u) atTop (𝓝 0) ∧
      IntegralBounds (p.I ∘ u) (p.J ∘ u) := by
  choose T ht hW using fun j : ℕ =>
    log_width W hw (show 0 < rate j by unfold rate; positivity) (j+1:ℝ)
  have valid : Widths W T := fun j => ⟨ht j,hW j⟩
  have ht' : ∀ j, 0 ≤ T j := fun j => by linarith [ht j]
  have first := annular_escape (s := fun j => p.level (p.h j (T j)))
    p.hc p.hk ht' (p.cutoff T valid)
  have upper := (p.project T valid first).upper
  have hlim : Tendsto (fun j => p.C*err j) atTop (𝓝 0) := by simpa using err_zero.const_mul p.C
  have hlim' : Tendsto (fun j => p.C*(err j + err j)) atTop (𝓝 0) := by
    simpa using (err_zero.add err_zero).const_mul p.C
  refine ⟨fun j => p.h j (T j),⟨first,disk_shift (p.disk T valid) upper⟩,?_,?_⟩
  · exact (integral_bounds (I := fun _ => 0) (C := 0)
      (fun j => ⟨by simpa using (abs_nonneg _).trans (p.metric T valid j),
        p.metric T valid j⟩) hlim).2
  · apply integral_bounds (C := p.B) _ hlim'
    intro j
    have h := p.integrals T valid j
    have le := mul_le_mul_of_nonneg_left
      (add_le_add (small_radius j (ht' j)).2 (le_refl (err j))) p.hc
    exact ⟨h.1.trans (add_le_add le_rfl le),h.2.trans le⟩

end YauSpectral
