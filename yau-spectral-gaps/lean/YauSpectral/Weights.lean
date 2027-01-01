module

public import YauSpectral.Diagonal

/-! Counterexamples for weights with zero lower growth ratio. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace YauSpectral

/-- Quantified version of liminf W/gauge = 0 for nonnegative W and an
eventually positive gauge. W need not be continuous. -/
def Weak (W gauge : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, ∀ ε : ℝ, 0 < ε → ∃ x ≥ T, W x ≤ ε * gauge x

/-- At fixed frequency let F be the curvature prefactor. Substitution
x = F t offsets any cost depending only on frequency. -/
theorem power_schedule (W : ℝ → ℝ) (n : ℕ)
    (hw : Weak W (fun x => x^(n-1))) (F : ℕ → ℝ) (hf : ∀ j, 0 < F j) :
    Patch.Cofinal (fun j t N => N = j ∧
      F j ^ n * W (F j*t) / (F j*t)^(n-1) ≤ err j) := by
  intro j T
  have h := hf j
  have hp : 0 < F j^n := by positivity
  obtain ⟨x,hx,hW⟩ := hw (max 1 (F j*T)) (err j / F j^n) (div_pos (err_pos j) hp)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  have hx' : 0 < x := by linarith
  refine ⟨x / F j,j, (le_div_iff₀ h).mpr (by linarith), le_rfl,rfl,?_⟩
  rw [mul_div_cancel₀ _ h.ne', div_le_iff₀ (by positivity : 0 < x^(n-1))]
  apply (mul_le_mul_of_nonneg_left hW hp.le).trans
  rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']

/-- The two integral conclusions in (1.5), written for their numerical
values I and J on a sequence of metrics. -/
def IntegralBounds (I J : ℕ → ℝ) : Prop :=
  (∃ B, ∀ j, I j ≤ B) ∧ Tendsto J atTop (𝓝 0)

theorem integral_bounds {I J e : ℕ → ℝ} {C : ℝ}
    (h : ∀ j, I j ≤ C + e j ∧ |J j| ≤ e j) (lim : Tendsto e atTop (𝓝 0)) :
    IntegralBounds I J := by
  constructor
  · obtain ⟨B,hb⟩ := lim.bddAbove_range
    exact ⟨C+B,fun j => (h j).1.trans (add_le_add le_rfl (hb (Set.mem_range_self j)))⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using lim.neg : Tendsto (fun j => -e j) atTop (𝓝 0)) lim
      (Eventually.of_forall fun j => (abs_le.mp (h j).2).1)
      (Eventually.of_forall fun j => (abs_le.mp (h j).2).2)

theorem uniform_of_frequency {M : Type*} {p : Patch M} (z : Patch.Path p)
    (d : M → ℝ) {C : ℝ} (estimate : ∀ j, |d (z.metrics j)| ≤ C * err (z.N j)) :
    Tendsto (fun j => d (z.metrics j)) atTop (𝓝 0) := by
  have h : Tendsto (fun j => C * err (z.N j)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (err_zero.comp z.freq).const_mul C
  exact (integral_bounds (I := fun _ => 0) (C := 0)
    (fun j => ⟨by simpa using (abs_nonneg _).trans (estimate j), estimate j⟩) h).2

/-- F N absorbs the constants in the volume and curvature estimates.
I and J are the two functionals in (1.5) and d is the uniform metric error. -/
theorem power_examples {M : Type*} (p : Patch M) (tests : p.EscapeTests)
    (n : ℕ) (_hn : 2 ≤ n) (W : ℝ → ℝ) (hw : Weak W (fun x => x^(n-1)))
    (F : ℕ → ℝ) (hf : ∀ j, 0 < F j) (I J d : M → ℝ) (B C : ℝ)
    (metric : ∀ z : p.Path, ∀ j, |d (z.metrics j)| ≤ C * err (z.N j))
    (volume : ∀ z : p.Path, ∀ j, let x := F (z.N j)*z.t j
                               let e := F (z.N j)^n * W x / x^(n-1)
                               I (z.metrics j) ≤ B + e ∧ |J (z.metrics j)| ≤ e) :
    ∃ z : p.Path, Escape z.levels p.base ∧ Tendsto (d ∘ z.metrics) atTop (𝓝 0) ∧
      IntegralBounds (I ∘ z.metrics) (J ∘ z.metrics) := by
  obtain ⟨z,hz,he⟩ := p.escape tests (power_schedule W n hw F hf)
  refine ⟨z,he,uniform_of_frequency z d (metric z),integral_bounds (C := B) ?_ err_zero⟩
  intro j
  have h := volume z j
  dsimp only at h
  rw [(hz j).1] at h
  exact ⟨h.1.trans (add_le_add le_rfl (hz j).2),h.2.trans (hz j).2⟩

/-- For every positive logarithmic scale a, including 3((j+1)³+1), the
annular width T can be taken arbitrarily large. -/
theorem log_width (W : ℝ → ℝ) (hw : Weak W (fun x => Real.log (2+x)))
    {a : ℝ} (ha : 0 < a) (L : ℝ) :
    ∃ T ≥ L, W (Real.exp (a*T)) ≤ T := by
  obtain ⟨x,hx,hW⟩ := hw (max 2 (Real.exp (a*L))) (1/(2*a)) (by positivity)
  obtain ⟨hx₂,hxL⟩ := max_le_iff.mp hx
  have hp : 0 < x := by linarith
  have hlog := Real.log_le_log (by linarith : 0 < 2+x) (by nlinarith : 2+x ≤ x*x)
  rw [Real.log_mul hp.ne' hp.ne'] at hlog
  have hl := Real.log_le_log (Real.exp_pos _) hxL
  rw [Real.log_exp] at hl
  refine ⟨Real.log x/a,(le_div_iff₀ ha).mpr (by linarith),?_⟩
  rw [mul_div_cancel₀ _ ha.ne',Real.exp_log hp]
  apply hW.trans
  field_simp
  linarith

end YauSpectral
