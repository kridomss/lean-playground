module

public import Playground.Tridiagonal
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.FieldSimp

/-! Section 5. Rank-one differences in factored form R x = f(x) u. -/

@[expose] public section
noncomputable section
namespace YauPositiveScal

open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def lineOp (u : V) (f : V →ₗ[K] K) : End K V := f.smulRight u

theorem line_apply (u : V) (f : V →ₗ[K] K) (x : V) : lineOp u f x = f x • u := rfl

theorem line_square (u : V) (f : V →ₗ[K] K) :
    lineOp u f * lineOp u f = f u • lineOp u f := by
  ext x
  simp only [mul_apply_eq_comp, line_apply, map_smul, LinearMap.smul_apply,smul_smul]
  rw [mul_comm]

theorem sandwich (u v : V) (f g : V →ₗ[K] K) :
    lineOp u f * lineOp v g * lineOp u f = (f v * g u) • lineOp u f := by
  ext x
  simp only [mul_apply_eq_comp,line_apply,map_smul,LinearMap.smul_apply,smul_smul]
  congr 1
  ring

theorem line_product_zero {u v : V} {f g : V →ₗ[K] K} (h : f v = 0) :
    lineOp u f * lineOp v g = 0 := by
  ext x
  simp [line_apply,h]

theorem far_pair {u v : V} {f g : V →ₗ[K] K} (hu : u ≠ 0) (hg : g ≠ 0)
    (diag : f u = g v) (ne : lineOp u f ≠ lineOp v g)
    (comm : lineOp u f * lineOp v g = lineOp v g * lineOp u f) : f v = 0 := by
  by_contra h
  have h' : g u ≠ 0 := by
    intro hz
    have he := comm.trans (line_product_zero hz)
    apply hg
    ext x
    have hx := DFunLike.congr_fun he x
    simp only [mul_apply_eq_comp,line_apply,map_smul,LinearMap.zero_apply,
      smul_eq_zero] at hx
    exact hx.resolve_right (not_or.mpr ⟨h,hu⟩)
  apply ne
  apply smul_right_injective (End K V) (mul_ne_zero h h')
  calc
    (f v * g u) • lineOp u f = _ := (sandwich u v f g).symm
    _ = g v • (lineOp u f * lineOp v g) := by
      rw [mul_assoc,← comm,← mul_assoc,line_square,diag,smul_mul_assoc]
    _ = lineOp v g * lineOp u f * lineOp v g := by
      rw [mul_assoc,comm,← mul_assoc,line_square,smul_mul_assoc]
    _ = _ := by rw [sandwich,mul_comm]

theorem adjacent_pair {u v : V} {f g : V →ₗ[K] K} {z : K}
    (hu : f u = z-1) (hv : g v = z-1) (ne : lineOp u f ≠ lineOp v g)
    (braid : (1+lineOp u f)*(1+lineOp v g)*(1+lineOp u f) =
      (1+lineOp v g)*(1+lineOp u f)*(1+lineOp v g)) : f v * g u = -z := by
  let R := lineOp u f
  let S := lineOp v g
  have h : (z + f v*g u) • (R-S) = (0 : End K V) := by
    calc
      _ = R - S + R*R - S*S + R*S*R - S*R*S := by
        unfold R S
        rw [line_square,line_square,hu,hv,sandwich,sandwich,mul_comm (g u)]
        module
      _ = (1+R)*(1+S)*(1+R) - (1+S)*(1+R)*(1+S) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr braid
  exact eq_neg_of_add_eq_zero_right ((smul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ne))

/-- The eigenvalue z is common to the image lines by conjugacy. Distinctness
of generators is an input here. -/
structure LineFamily (m : ℕ) (z : K) (u : ℕ → V) (f : ℕ → V →ₗ[K] K) : Prop where
  nz : z ≠ 0
  vectors : ∀ i < m, u i ≠ 0
  forms : ∀ i < m, f i ≠ 0
  diag : ∀ i < m, f i (u i) = z-1
  different : ∀ i < m, ∀ j < m, i ≠ j → lineOp (u i) (f i) ≠ lineOp (u j) (f j)
  commute : ∀ i < m, ∀ j < m, i+1 < j ∨ j+1 < i →
    (1+lineOp (u i) (f i))*(1+lineOp (u j) (f j)) =
    (1+lineOp (u j) (f j))*(1+lineOp (u i) (f i))
  braid : ∀ i, i+1 < m →
    let A := 1+lineOp (u i) (f i)
    let B := 1+lineOp (u (i+1)) (f (i+1))
    A*B*A = B*A*B

theorem line_chain {m : ℕ} {z : K} {u : ℕ → V} {f : ℕ → V →ₗ[K] K}
    (H : LineFamily m z u f) : Playground.Chain m z u f := by
  refine ⟨H.diag,?_,?_⟩
  · intro i hi j hj hd
    apply far_pair (H.vectors i hi) (H.forms j hj)
      ((H.diag i hi).trans (H.diag j hj).symm) (H.different i hi j hj (by omega))
    have e := H.commute i hi j hj hd
    simp only [add_mul,mul_add,mul_one,one_mul] at e
    exact add_left_cancel (by
      simpa only [add_assoc,add_left_comm,add_comm] using e :
        (1 + lineOp (u i) (f i) + lineOp (u j) (f j)) + lineOp (u i) (f i)*lineOp (u j) (f j) =
        _ + lineOp (u j) (f j)*lineOp (u i) (f i))
  · intro i hi
    exact adjacent_pair (H.diag i (by omega)) (H.diag _ hi)
      (H.different i (by omega) _ hi (by omega)) (H.braid i hi)

end YauPositiveScal
