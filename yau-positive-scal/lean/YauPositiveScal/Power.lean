module

public import YauPositiveScal.RankOne
public import Mathlib.Tactic.LinearCombination

/-! The critical power in the rank-one case. -/

@[expose] public section
noncomputable section
namespace YauPositiveScal


open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem eigen_power (T : End K V) (x : V) (c : K) (h : T x = c • x) (k : ℕ) :
    (T^k) x = c^k • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_smul,h,smul_smul,pow_succ]

def pairOp (u v : V) (f g : V →ₗ[K] K) := (1 + lineOp u f) * (1 + lineOp v g)

theorem plane_power {u v : V} {f g : V →ₗ[K] K} {z : K}
    (hu : f u = z-1) (hv : g v = z-1) (h : f v * g u = -z) :
    let P := pairOp u v f g
    (P^3) u = (-z)^3 • u ∧ (P^3) v = (-z)^3 • v := by
  let P := pairOp u v f g
  have h₁ : P u = g u • v := by
    simp only [P,pairOp,mul_apply_eq_comp,LinearMap.add_apply,one_apply_eq_self,
      line_apply,map_add,map_smul,hu]
    calc
      _ = g u • v + (z+f v*g u) • u := by module
      _ = _ := by rw [h]; simp
  have h₂ : P v = (z*f v) • u + z • v := by
    simp only [P,pairOp,mul_apply_eq_comp,LinearMap.add_apply,one_apply_eq_self,
      line_apply,map_add,map_smul,hv]
    module
  have h₃ : P (P v) = (z^2*f v) • u := by
    rw [h₂,map_add,map_smul,map_smul,h₁,h₂]
    calc
      _ = (z^2*f v) • u + (z*(f v*g u+z)) • v := by module
      _ = _ := by rw [h]; simp
  change (P^3) u = _ ∧ (P^3) v = _
  simp only [pow_succ,pow_zero,one_mul,mul_apply_eq_comp]
  constructor
  · rw [h₁,map_smul,map_smul,h₃,smul_smul]
    congr 1
    linear_combination z^2*h
  · rw [h₃,map_smul,h₁,smul_smul]
    congr 1
    linear_combination z^2*h

theorem split_plane {u v : V} {f g : V →ₗ[K] K} {z : K}
    (hu : f u = z-1) (hv : g v = z-1) (h : f v * g u = -z)
    (reg : (z-1)^2+z ≠ 0) (x : V) :
    ∃ a b : K, ∃ w : V, f w = 0 ∧ g w = 0 ∧ x = a • u + b • v + w := by
  let a := ((z-1)*f x-f v*g x)/((z-1)^2+z)
  let b := ((z-1)*g x-g u*f x)/((z-1)^2+z)
  refine ⟨a,b,x-(a • u+b • v),?_,?_,by abel⟩
  · simp only [map_sub,map_add,map_smul,hu,smul_eq_mul,a,b]
    field_simp
    linear_combination f x*h
  · simp only [map_sub,map_add,map_smul,hv,smul_eq_mul,a,b]
    field_simp
    linear_combination g x*h

/-- Independence of the first two lines together with the absence of a
common fixed vector on their span, in coordinates. -/
def NoFixed (u v : V) (f g : V →ₗ[K] K) : Prop :=
  ∀ a b : K, f (a • u + b • v) = 0 → g (a • u + b • v) = 0 → a = 0 ∧ b = 0

theorem regular {u v : V} {f g : V →ₗ[K] K} {z : K}
    (hz : z ≠ 0) (hu : f u = z-1) (hv : g v = z-1) (h : f v * g u = -z)
    (nf : NoFixed u v f g) : (z-1)^2+z ≠ 0 := by
  intro e
  have a := nf (f v) (1-z) (by
    simp only [map_add,map_smul,hu,smul_eq_mul]
    ring) (by
    simp only [map_add,map_smul,hv,smul_eq_mul]
    linear_combination h - e)
  rw [a.1,zero_mul] at h
  exact hz (neg_eq_zero.mp h.symm)

variable [FiniteDimensional K V]

theorem rank_one {m : ℕ} {z : K} {u : ℕ → V} {f : ℕ → V →ₗ[K] K}
    (hm : 2 ≤ m) (H : LineFamily m z u f)
    (nf : NoFixed (u 0) (u 1) (f 0) (f 1)) :
    m ≤ finrank K V + 1 ∧ (finrank K V < m →
      pairOp (u 0) (u 1) (f 0) (f 1) ^ (3*(m+1)) = 1) := by
  have hc := line_chain H
  refine ⟨hc.rank_bound H.nz,fun hd => ?_⟩
  have hres : ((-z)^3)^(m+1) = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,hc.resonance H.nz hd,one_pow]
  have ha := H.diag 0 (by omega)
  have hb := H.diag 1 (by omega)
  have hp := hc.pair 0 (by omega)
  have reg := regular H.nz ha hb hp nf
  obtain ⟨hu,hv⟩ := plane_power ha hb hp
  let P := pairOp (u 0) (u 1) (f 0) (f 1)
  ext x
  obtain ⟨a,b,w,hf,hg,rfl⟩ := split_plane ha hb hp reg x
  have hw : P w = (1 : K) • (w : V) := by
    simp [P,pairOp,line_apply,hf,hg]
  rw [one_apply_eq_self,map_add,map_add,map_smul,map_smul,
    eigen_power P w (1 : K) hw,one_pow,one_smul,pow_mul,
    eigen_power _ _ _ hu,eigen_power _ _ _ hv,hres,one_smul,one_smul]

end YauPositiveScal
