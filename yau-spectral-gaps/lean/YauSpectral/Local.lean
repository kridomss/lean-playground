module

public import YauSpectral.Prelude

/-! Local test functions, the moment constraint and Proposition 2.2. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace YauSpectral

/-- Expansion in one orthonormal direction, after factoring out the density. -/
theorem cancellation (x y a c : ℝ) :
    (x - c * a * y)^2 + 2 * c * a * (x - c * a * y) * y =
      x^2 - c^2 * a^2 * y^2 := by
  ring

/-- Choose the amplitude before the frequency. The constants absorb the bounded
Ricci term and the cutoff energy. The sign of the coupling is immaterial. -/
theorem amplitude {c d : ℝ} (hc : c ≠ 0) (hd : 0 < d) (C : ℝ) :
    ∃ A : ℝ, 0 < A ∧ C - d * c^2 * A^2 ≤ -1 := by
  have h : 0 < d * c^2 := by positivity
  obtain ⟨A,hA⟩ := exists_gt (max 1 ((C + 1) / (d * c^2)))
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hA
  refine ⟨A, by linarith, ?_⟩
  have h₁ := (div_lt_iff₀ h).mp hb
  have h₂ := mul_le_mul_of_nonneg_left (show A ≤ A^2 by nlinarith) h.le
  linarith

/-- After division by a positive common factor the two test bounds read
Q ≤ -κ t B and 0 < mass ≤ B. Here t is the inverse squared radius. -/
theorem negative_test {q mass B κ t first : ℝ} (hm : 0 < mass) (hb : mass ≤ B)
    (hk : 0 < κ) (ht : 0 < t) (hq : q ≤ -(κ*t)*B) (hr : first * mass ≤ q) :
    first ≤ -(κ*t) := by
  apply le_of_mul_le_mul_right _ hm
  exact hr.trans (hq.trans (mul_le_mul_of_nonpos_left hb (by
    exact neg_nonpos.mpr (mul_nonneg hk.le ht.le))))

/-- The Poincaré estimate uses the ordinary mean as a competitor. The
ground-state identity bounds the local weighted energy by the global excess. -/
theorem local_moment {m M H P E D t mass excess : ℝ}
    (hM : 0 ≤ M) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (harnack : M ≤ H*m) (poincare : t*mass ≤ P*M^2*E)
    (weighted : m^2*E ≤ D) (ground : D ≤ excess) :
    t*mass ≤ P*H^2 * excess := by
  calc
    t*mass ≤ P*M^2*E := poincare
    _ ≤ P*(H*m)^2*E := by gcongr
    _ = P*H^2 * (m^2*E) := by ring
    _ ≤ P*H^2 * excess := mul_le_mul_of_nonneg_left (weighted.trans ground) (by positivity)

/-- A linear constraint on the first two modes always has a nonzero solution. -/
theorem two_modes (a b : ℝ) :
    ∃ x y : ℝ, 0 < x^2 + y^2 ∧ a*x + b*y = 0 := by
  by_cases ha : a = 0
  · exact ⟨1, 0, by norm_num, by simp [ha]⟩
  exact ⟨b, -a, by nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b], by ring⟩

/-- The inequality follows on the kernel of the moment. In coordinates of
an orthonormal eigenbasis the excess energy is exactly gap times y². -/
theorem gap_lower {t κ C P g : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P) (a b : ℝ)
    (mass : ℝ → ℝ → ℝ)
    (globalBound : ∀ x y, κ*t*(x^2+y^2) - C*t*mass x y ≤ g*y^2)
    (moment : ∀ x y, a*x+b*y = 0 → t*mass x y ≤ P*(g*y^2))
    (hg : 0 ≤ g) : κ*t/(1+C*P) ≤ g := by
  obtain ⟨x,y,hxy,hzero⟩ := two_modes a b
  apply (div_le_iff₀ (by positivity : 0 < 1+C*P)).mpr
  apply le_of_mul_le_mul_right _ hxy
  have hm := mul_le_mul_of_nonneg_left (moment x y hzero) hC
  have hge : 0 ≤ g*(1+C*P)*x^2 := by positivity
  linarith [globalBound x y]

theorem gap_upper {t C B first second : ℝ} (ht : 1 ≤ t) (hB : 0 ≤ B)
    (hf : -(C*t) ≤ first) (hs : second ≤ B) :
    second - first ≤ (B+C)*t := by nlinarith

/-- Uniform H¹ and scaled local mass bounds on the normalized moment kernel.
These are the two estimates used before applying Rellich compactness. -/
theorem compact_bounds {q μ K P C D tMass : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hq : q ≤ K) (moment : tMass ≤ P*(q-μ))
    (globalBound : D/2 - C - C*tMass ≤ q) :
    tMass ≤ P*(K-μ) ∧ D ≤ 2*(K+C+C*P*(K-μ)) := by
  have hm := moment.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hq μ) hP)
  exact ⟨hm, by linarith [mul_le_mul_of_nonneg_left hm hC]⟩

end YauSpectral
