module

public import RobinSpectrum.Scale

/-! Half-mass selection and localization for any sequence of such cuts. -/

@[expose] public section
noncomputable section
namespace RobinSpectrum


open Filter Topology

variable {R : RobinLaplacian} {p : ℕ → ℝ → ℝ} {μ : ℕ → ℝ → ℝ}
    {ε W E : ℝ} {m : ℕ}

/-- These are the analytic inputs at a single Dirichlet level E. In the
application μ n is the order-n quasimode energy. No comparison of a
selected Robin eigenvalue with either fixed energy is assumed. -/
structure LevelData (R : RobinLaplacian) (p : ℕ → ℝ → ℝ) (μ : ℕ → ℝ → ℝ)
    (ε W E : ℝ) (m : ℕ) where
  full : ∀ A : ℝ, ∀ᶠ k in atTop, ∀ x ∈ Set.Icc A 0, 1-ε < p k x
  tests : Tests R (fun k => window p k ε) ε μ
  center : Tendsto (μ 1) atBot (𝓝 E)
  low : ℝ
  high : ℝ
  lower : low < E
  upper : E < high
  below : ∀ᶠ k in atTop, high < R.D k
  weylLow : Tendsto (fun k => -inverse R k low / scale W m k) atTop (𝓝 1)
  weylHigh : Tendsto (fun k => -inverse R k high / scale W m k) atTop (𝓝 1)

theorem fixed_energy_bracket (X : LevelData R p μ ε W E m) (he : 0 < ε) :
    Nonempty (Bracket R (fun k => window p k ε) W m) := by
  refine ⟨⟨X.low,X.high,X.below,?_,X.weylLow,X.weylHigh⟩⟩
  obtain ⟨D,_,est⟩ := expansion he X.tests 1 (by decide)
  have inf : Tendsto (fun a : ℝ => |a|^(1+1:ℕ)) atBot atTop :=
    (tendsto_pow_atTop (by decide : (1+1:ℕ) ≠ 0)).comp tendsto_abs_atBot_atTop
  have small : Tendsto (fun a : ℝ => D/|a|^(1+1:ℕ)) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop inf
  have hl := (X.center.sub small).eventually (Ioi_mem_nhds (by simpa using X.lower :
    X.low < E - 0))
  have hu := (X.center.add small).eventually (Iio_mem_nhds (by simpa using X.upper :
    E + 0 < X.high))
  obtain ⟨A,hA⟩ := eventually_atBot.mp (hl.and hu)
  filter_upwards [est,window_escape X.full A] with k hk hA'
  intro a ha
  obtain ⟨_,l,u⟩ := hk a ha
  obtain ⟨low,high⟩ := hA a (hA' a ha).le
  exact ⟨(le_of_lt low).trans l,
    (R.ordered a (Nat.le_succ k)).trans (u.trans (le_of_lt high))⟩

/-- The parameter is chosen once, independently of N. The conclusions
also apply to every other sequence of negative half-mass parameters. -/
theorem selected_gaps (X : LevelData R p μ ε W E m) (he : 0 < ε) (he' : ε < 1/2)
    (h : Motion R) (simple : ∀ a, StrictMono (R.eig a)) (hw : 0 < W) (hm : 0 < m)
    (cont : ∀ k, Continuous (p k)) (neg : ∀ k, Tendsto (p k) atBot (𝓝 0))
    (full : Tendsto (fun k => p k 0) atTop (𝓝 1)) :
    (∀ᶠ k in atTop, ∃ a < (0:ℝ), p k a = 1/2) ∧
    ∀ a : ℕ → ℝ, (∀ᶠ k in atTop, a k < 0 ∧ p k (a k) = 1/2) →
      Tendsto a atTop atBot ∧ Tendsto (fun k => -a k / scale W m k) atTop (𝓝 1) ∧
      ∀ N : ℕ, 0 < N → ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
        0 < R.eig (a k) (k+1) - R.eig (a k) k ∧
        R.eig (a k) (k+1) - R.eig (a k) k ≤ C/((k:ℝ)+1)^N := by
  refine ⟨half_mass cont neg full,?_⟩
  intro a ha
  have win : ∀ᶠ k in atTop, a k ∈ window p k ε := by
    filter_upwards [ha] with k hk
    exact ⟨hk.1.le,by linarith [hk.2],by linarith [hk.2]⟩
  obtain ⟨B⟩ := fixed_energy_bracket X he
  refine ⟨tendsto_atBot.mpr (fun A => ?_),location h hw B win,?_⟩
  · filter_upwards [win,window_escape X.full A] with k hk hA
    exact (hA _ hk).le
  · intro N hn
    obtain ⟨C,hc,est⟩ := small_gaps h hw hm B he X.tests N hn
    refine ⟨C,hc,?_⟩
    filter_upwards [win,est] with k hk ev
    exact ⟨sub_pos.mpr (simple _ (Nat.lt_succ_self _)),(ev _ hk).2⟩

end RobinSpectrum
