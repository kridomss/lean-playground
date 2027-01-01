module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! Dimension bounds from a chain of vectors paired with a tridiagonal family of functionals. -/

@[expose] public section
noncomputable section
namespace Playground

open Module Finset
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Only entries 0 through m-1 are used. No choice of bases or normalization
of the two off-diagonals is required. -/
structure Chain (m : ℕ) (z : K) (u : ℕ → V) (f : ℕ → V →ₗ[K] K) : Prop where
  diag : ∀ i < m, f i (u i) = z - 1
  far : ∀ i < m, ∀ j < m, i+1 < j ∨ j+1 < i → f i (u j) = 0
  pair : ∀ i, i+1 < m → f i (u (i+1)) * f (i+1) (u i) = -z

namespace Chain
variable {m : ℕ} {z : K} {u : ℕ → V} {f : ℕ → V →ₗ[K] K}

def weight (u : ℕ → V) (f : ℕ → V →ₗ[K] K) (i : ℕ) : K :=
  ∏ j ∈ range i, f j (u (j+1))

theorem weight_ne_zero (H : Chain m z u f) (hz : z ≠ 0) {i : ℕ} (hi : i < m) :
    weight u f i ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j hj
  have lt := mem_range.mp hj
  exact left_ne_zero_of_mul (by rw [H.pair j (by omega)]; exact neg_ne_zero.mpr hz :
    f j (u (j+1)) * f (j+1) (u j) ≠ 0)

/-- Any dependence is determined by its first coefficient. The final
boundary equation at i=m-1 also forces the root-of-unity condition. -/
theorem recurrence (H : Chain m z u f) (x : ℕ → K)
    (hx : ∑ j ∈ range m, x j • u j = 0) (hm : x m = 0) :
    ∀ i < m, weight u f (i+1)*x (i+1) + z*(weight u f i*x i) = x 0 := by
  intro i hi
  have row (k : ℕ) (hk : k < m) :
      x (k+1) * f k (u (k+1)) + x k*(z-1) +
        (if k = 0 then 0 else x (k-1)*f k (u (k-1))) = 0 := by
    have eq := congrArg (f k) hx
    rw [map_sum, map_zero] at eq
    have split : ∀ j ∈ range m, f k (x j • u j) =
        (if k+1 = j then x j * f k (u j) else 0) +
        (if k = j then x j * (z-1) else 0) +
        (if k-1 = j then (if k = 0 then 0 else x j*f k (u j)) else 0) := by
      intro j hj
      have hj' := mem_range.mp hj
      rw [map_smul, smul_eq_mul]
      by_cases he : k = j
      · subst j
        rw [H.diag k hk]
        by_cases hk' : k = 0
        · simp [hk']
        · simp [show k-1 ≠ k by omega]
      by_cases ha : k+1 = j
      · simp [he,ha,show k-1 ≠ j by omega]
      by_cases hb : k-1 = j
      · simp [he,ha,hb,show k ≠ 0 by omega]
      simp [he,ha,hb,H.far k hk j hj' (by omega)]
    rw [sum_congr rfl split, sum_add_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq,
      sum_ite_eq, ite_eq_left (mem_range.mpr hk), ite_eq_left (mem_range.mpr (by omega : k-1 < m))] at eq
    by_cases h : k+1 < m
    · simpa only [mem_range, ite_eq_left h] using eq
    · have he : k+1 = m := by omega
      simpa [he,hm] using eq
  induction i with
  | zero =>
    have h := row 0 hi
    simp [weight] at h ⊢
    linear_combination h
  | succ i ih =>
    have h := row (i+1) hi
    rw [ite_eq_right (by omega : i+1 ≠ 0),Nat.add_sub_cancel] at h
    have prev := ih (by omega)
    unfold weight at prev ⊢
    rw [prod_range_succ] at prev
    rw [prod_range_succ,prod_range_succ]
    let w := ∏ j ∈ range i, f j (u (j+1))
    linear_combination prev + w * f i (u (i+1)) * h - w * x i * H.pair i hi

theorem boundary (H : Chain m z u f) (x : ℕ → K)
    (hx : ∑ j ∈ range m, x j • u j = 0) (hm : x m = 0) :
    ∀ i ≤ m, (1+z)*(weight u f i*x i) = (1-(-z)^(i+1))*x 0 := by
  intro i hi
  induction i with
  | zero => simp [weight]
  | succ i ih =>
    rw [pow_succ (-z) (i+1)]
    linear_combination (1+z) * H.recurrence x hx hm i (by omega) - z * ih (by omega)

theorem null_first (H : Chain m z u f) (hz : z ≠ 0) (x : ℕ → K)
    (hx : ∑ j ∈ range m, x j • u j = 0) (hm : x m = 0) (h0 : x 0 = 0) :
    ∀ i < m, x i = 0 := by
  intro i hi
  induction i with
  | zero => exact h0
  | succ i ih =>
    have e := H.recurrence x hx hm i (by omega)
    rw [ih (by omega),h0,mul_zero,mul_zero,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (H.weight_ne_zero hz hi)

def pad (c : Fin m → K) (i : ℕ) : K := if h : i < m then c ⟨i,h⟩ else 0

theorem pad_sum (c : Fin m → K) (v : ℕ → V) :
    ∑ i : Fin m, c i • v i = ∑ j ∈ range m, pad c j • v j := by
  rw [sum_fin_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  simp [pad,mem_range.mp hi]

variable [FiniteDimensional K V]

theorem rank_bound (H : Chain m z u f) (hz : z ≠ 0) :
    m ≤ finrank K V + 1 := by
  let v (i : ℕ) : V × K := (u i, if i = 0 then 1 else 0)
  have hl : LinearIndependent K (fun i : Fin m => v i) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h i
    rw [pad_sum c v] at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp [v,Prod.fst_sum] at h₁
    have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    simp [v,Prod.snd_sum,mul_ite,hm] at h₂
    have he : pad c m = 0 := by simp [pad]
    simpa [pad,i.isLt] using H.null_first hz (pad c) h₁ he h₂ i i.isLt
  simpa [finrank_prod] using hl.fintype_card_le_finrank

theorem resonance (H : Chain m z u f) (hz : z ≠ 0) (hd : finrank K V < m) :
    (-z)^(m+1) = 1 := by
  by_contra bad
  have hl : LinearIndependent K (fun i : Fin m => u i) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h i
    rw [pad_sum c u] at h
    have he : pad c m = 0 := by simp [pad]
    have hb := H.boundary _ h he m le_rfl
    rw [he,mul_zero,mul_zero] at hb
    have h₀ := (mul_eq_zero.mp hb.symm).resolve_left (sub_ne_zero.mpr (Ne.symm bad))
    simpa [pad,i.isLt] using H.null_first hz (pad c) h he h₀ i i.isLt
  exact (not_le.mpr hd) (by simpa using hl.fintype_card_le_finrank)

end Chain
end Playground
