module

public import RobinSpectrum.Projection
public import RobinSpectrum.DirichletToNeumann
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Weyl localization and arbitrary powers of the lower index. -/

@[expose] public section
noncomputable section
namespace RobinSpectrum


open Filter Topology

/-- With m = d-1, W is the Weyl coefficient 2π/(ω_m |∂M|)^(1/m). -/
def scale (W : ℝ) (m k : ℕ) := W*((k:ℝ)+1)^((m:ℝ)⁻¹)

theorem scale_pos {W : ℝ} (hw : 0 < W) (m k : ℕ) : 0 < scale W m k := by
  unfold scale
  positivity

theorem window_escape {p : ℕ → ℝ → ℝ} {ε : ℝ}
    (full : ∀ A : ℝ, ∀ᶠ k in atTop, ∀ x ∈ Set.Icc A 0, 1-ε < p k x) (A : ℝ) :
    ∀ᶠ k in atTop, ∀ x ∈ window p k ε, x < A := by
  filter_upwards [full A] with k hk
  intro x hx
  exact lt_of_not_ge fun ha => (hk x ⟨ha,hx.1⟩).not_ge hx.2.2

variable {R : RobinLaplacian} {W ε : ℝ} {m : ℕ} {S : ℕ → Set ℝ}

/-- Fixed-energy comparison at two non-Dirichlet energies. The input Weyl
limits include the two different, fixed counting shifts. -/
structure Bracket (R : RobinLaplacian) (S : ℕ → Set ℝ) (W : ℝ) (m : ℕ) where
  low : ℝ
  high : ℝ
  below : ∀ᶠ k in atTop, high < R.D k
  inside : ∀ᶠ k in atTop, ∀ a ∈ S k, low ≤ R.eig a k ∧ R.eig a k ≤ high
  weylLow : Tendsto (fun k => -inverse R k low / scale W m k) atTop (𝓝 1)
  weylHigh : Tendsto (fun k => -inverse R k high / scale W m k) atTop (𝓝 1)

theorem compare_parameters (h : Motion R) (B : Bracket R S W m) :
    ∀ᶠ k in atTop, ∀ a ∈ S k, inverse R k B.low ≤ a ∧ a ≤ inverse R k B.high := by
  filter_upwards [B.below,B.inside] with k hk hi
  intro a ha
  obtain ⟨hl,hu⟩ := hi a ha
  exact ⟨(h.strict k).le_iff_le.mp ((inverse_eq h (hl.trans_lt (h.below a k))).le.trans hl),
    (h.strict k).le_iff_le.mp (hu.trans (inverse_eq h hk).symm.le)⟩

theorem location (h : Motion R) (hw : 0 < W) (B : Bracket R S W m)
    {a : ℕ → ℝ} (ha : ∀ᶠ k in atTop, a k ∈ S k) :
    Tendsto (fun k => -a k / scale W m k) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' B.weylHigh B.weylLow
  · filter_upwards [ha,compare_parameters h B] with k hk he
    exact div_le_div_of_nonneg_right (neg_le_neg (he _ hk).2) (scale_pos hw m k).le
  · filter_upwards [ha,compare_parameters h B] with k hk he
    exact div_le_div_of_nonneg_right (neg_le_neg (he _ hk).1) (scale_pos hw m k).le

theorem uniform_scale (h : Motion R) (hw : 0 < W) (B : Bracket R S W m) :
    ∀ᶠ k in atTop, ∀ a ∈ S k, scale W m k / 2 ≤ |a| := by
  filter_upwards [compare_parameters h B,
    B.weylHigh.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with k hk he
  intro a ha
  have e := (lt_div_iff₀ (scale_pos hw m k)).mp he
  linarith [(hk a ha).2, neg_le_abs a]

theorem scale_power (hw : 0 < W) (hm : 0 < m) {k : ℕ} {a : ℝ}
    (ha : scale W m k / 2 ≤ |a|) (N : ℕ) :
    ((k:ℝ)+1)^N ≤ ((2/W)^m)^N * |a|^(m*N) := by
  have b : ((k:ℝ)+1)^((m:ℝ)⁻¹) ≤ (2/W)*|a| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hw]
    unfold scale at ha
    linarith
  have hb := pow_le_pow_left₀ (by positivity) b m
  rw [Real.rpow_inv_natCast_pow (by positivity) hm.ne',mul_pow] at hb
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hb N

/-- Bounds from the quasimode construction, before comparison with k.
They can be used for a window or a selected cut at a multiple eigenvalue. -/
def Tests (R : RobinLaplacian) (S : ℕ → Set ℝ) (ε : ℝ) (μ : ℕ → ℝ → ℝ) :=
  ∀ n : ℕ, 0 < n → ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ a ∈ S k,
    1 ≤ |a| ∧ Nonempty (Test (R.eig a) k (μ n a) ε (C / |a|^(n+1)))

theorem expansion {μ : ℕ → ℝ → ℝ} (he : 0 < ε) (T : Tests R S ε μ) (n : ℕ) (hn : 0 < n) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, ∀ a ∈ S k,
      1 ≤ |a| ∧ μ n a - D/|a|^(n+1) ≤ R.eig a k ∧
      R.eig a (k+1) ≤ μ n a + D/|a|^(n+1) := by
  obtain ⟨C,hc,hT⟩ := T n hn
  refine ⟨2*C/Real.sqrt ε,by positivity,?_⟩
  filter_upwards [hT] with k hk
  intro a ha
  obtain ⟨h₁,⟨t⟩⟩ := hk a ha
  obtain ⟨l,_,u,_⟩ := two_indices (R.ordered a) he (by positivity) t
  have e : 2*(C/|a|^(n+1))/Real.sqrt ε = (2*C/Real.sqrt ε)/|a|^(n+1) := by ring
  rw [e] at l u
  exact ⟨h₁,l,u⟩

theorem index_error (hw : 0 < W) (hm : 0 < m) {k : ℕ} {a D : ℝ} (hd : 0 < D)
    (hk : scale W m k / 2 ≤ |a|) (h₁ : 1 ≤ |a|) (N : ℕ) :
    D / |a|^(m*N+1) ≤ D*((2/W)^m)^N / ((k:ℝ)+1)^N := by
  have hp : 0 < |a| := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ hd.le
  exact (scale_power hw hm hk N).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (Nat.le_succ _)) (by positivity))

theorem small_gaps (h : Motion R) (hw : 0 < W) (hm : 0 < m) (B : Bracket R S W m)
    {μ : ℕ → ℝ → ℝ} (he : 0 < ε) (T : Tests R S ε μ) (N : ℕ) (hn : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ a ∈ S k,
      0 ≤ R.eig a (k+1) - R.eig a k ∧
      R.eig a (k+1) - R.eig a k ≤ C/((k:ℝ)+1)^N := by
  obtain ⟨D,hd,est⟩ := expansion he T (m*N) (by positivity)
  refine ⟨2*D*((2/W)^m)^N,by positivity,?_⟩
  filter_upwards [uniform_scale h hw B,est] with k hk hE
  intro a ha
  obtain ⟨h₁,hl,hu⟩ := hE a ha
  refine ⟨sub_nonneg.mpr (R.ordered a (Nat.le_succ k)),?_⟩
  apply le_trans _ (index_error hw hm (show 0 < 2*D by positivity) (hk a ha) h₁ N)
  rw [mul_div_assoc]
  linarith

def deviation (R : RobinLaplacian) (μ : ℕ → ℝ → ℝ) (k n : ℕ) (x : ℝ) :=
  R.eig x k + R.eig x (k+1) - 2*μ n x

theorem small_width (h : Motion R) (hw : 0 < W) (hm : 0 < m) (B : Bracket R S W m)
    {μ : ℕ → ℝ → ℝ} (he : 0 < ε) (T : Tests R S ε μ)
    (regular : ∀ n : ℕ, 0 < n → ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      ∀ a ∈ S k, ∀ b ∈ S k, a < b → ContinuousOn (deviation R μ k n) (Set.Icc a b) ∧
        ∀ t ∈ Set.Ioo a b, ∃ v, HasDerivAt (deviation R μ k n) v t ∧ 1/(2*C) ≤ v)
    (N : ℕ) (hn : 0 < N) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ k in atTop, Metric.diam (S k) ≤ A/((k:ℝ)+1)^N := by
  obtain ⟨D,hd,est⟩ := expansion he T (m*N) (by positivity)
  obtain ⟨C,hc,slope⟩ := regular (m*N) (by positivity)
  let K := 2*D*((2/W)^m)^N
  refine ⟨4*C*K,by unfold K; positivity,?_⟩
  filter_upwards [uniform_scale h hw B,est,slope] with k hk hE hS
  have bound : ∀ a ∈ S k, |deviation R μ k (m*N) a| ≤ K/((k:ℝ)+1)^N := by
    intro a ha
    obtain ⟨h₁,hl,hu⟩ := hE a ha
    apply le_trans _ (index_error hw hm (show 0 < 2*D by positivity) (hk a ha) h₁ N)
    rw [mul_div_assoc,abs_le]
    unfold deviation
    constructor <;> linarith [R.ordered a (Nat.le_succ k)]
  rw [mul_div_assoc]
  exact window_diameter hc (by unfold K; positivity) bound hS

end RobinSpectrum
