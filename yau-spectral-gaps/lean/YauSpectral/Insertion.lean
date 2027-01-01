module

public import YauSpectral.Prelude

/-! Finite insertion with multiplicities, Corollary 3.3. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace YauSpectral

def insertList : List ℝ → Levels → Levels
  | [], s => s
  | a :: tail, s => fun k => Nat.casesOn k a (insertList tail s)

/-- The list is nondecreasing and its largest element lies below s 0. -/
def Below : List ℝ → Levels → Prop
  | [], _ => True
  | a :: tail, s => a < s 0 ∧ a ≤ insertList tail s 0 ∧ Below tail s

variable {M : Type*} [PseudoMetricSpace M] {S : M → Levels}

/-- The single-insertion conclusion of Theorem 1.1 at every background. -/
def Single (S : M → Levels) : Prop :=
  ∀ g, ∀ μ < S g 0, ∃ h : ℕ → M, Tendsto h atTop (𝓝 g) ∧
    (∀ j, S (h j) 0 = μ) ∧ Shifted (S ∘ h) (S g)

theorem approximate_list (one : Single S) (g : M) (l : List ℝ) (hl : Below l (S g))
    (K : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ h, dist h g < ε ∧ ∀ k ≤ K, |S h k - insertList l (S g) k| < ε := by
  induction l generalizing ε with
  | nil => exact ⟨g,by simpa,fun k _ => by simpa [insertList]⟩
  | cons a l ih =>
    obtain ⟨_,ha,hl'⟩ := hl
    obtain ⟨b,hb,hb'⟩ := ih hl' (show 0 < ε/4 by linarith)
    have hμ : a - ε/2 < S b 0 := by
      linarith [(abs_lt.mp (hb' 0 (Nat.zero_le _))).1]
    obtain ⟨h,hh,h₀,hs⟩ := one b _ hμ
    have hq : ∀ᶠ j in atTop, ∀ k ∈ Finset.range (K+1), |S (h j) (k+1) - S b k| < ε/4 :=
      (Finset.eventually_all _).mpr fun k _ => by
        simpa [Real.dist_eq, Function.comp_def] using
          (Metric.tendsto_nhds.mp (hs k) (ε/4) (by linarith))
    obtain ⟨j,hj,hk⟩ := ((Metric.tendsto_nhds.mp hh (ε/4) (by linarith)).and hq).exists
    refine ⟨h j,by linarith [dist_triangle (h j) b g],?_⟩
    rintro (_|k) hK
    · change |S (h j) 0 - a| < ε
      rw [h₀]
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    · change |S (h j) (k+1) - insertList l (S g) k| < ε
      have h₁ := abs_lt.mp (hk k (Finset.mem_range.mpr (by omega)))
      have h₂ := abs_lt.mp (hb' k (by omega))
      exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem finite_insertion (one : Single S) (g : M) (l : List ℝ) (hl : Below l (S g)) :
    ∃ h : ℕ → M, Tendsto h atTop (𝓝 g) ∧ ∀ k,
      Tendsto (fun j => S (h j) k) atTop (𝓝 (insertList l (S g) k)) := by
  choose h hd hs using fun j => approximate_list one g l hl j (err_pos j)
  refine ⟨h,Metric.tendsto_nhds.mpr ?_,fun k => Metric.tendsto_nhds.mpr ?_⟩
  · intro ε he
    filter_upwards [err_zero.eventually (gt_mem_nhds he)] with j hj
    exact (hd j).trans hj
  · intro ε he
    filter_upwards [err_zero.eventually (gt_mem_nhds he),eventually_ge_atTop k] with j hj hk
    rw [Real.dist_eq]
    exact (hs j k hk).trans hj

end YauSpectral
