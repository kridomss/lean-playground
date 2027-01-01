module

public import YauSpectral.Prelude

/-! Theorem 1.2, sufficient direction. Normalize all energy terms by the shifted background form. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace YauSpectral

/-- V = positive part + negative part, S = their difference.
A bound for either part and the signed integration-by-parts estimate
give the absolute curvature bound needed in Energy.absolute. -/
theorem one_sign {p n b a : ℝ} (one : p ≤ b ∨ n ≤ b) (signed : |p-n| ≤ a) :
    p+n ≤ 2*b+a := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp signed
  rcases one with hp | hn <;> linarith

/-- For one nonzero test, E is the shifted form ratio, posPart and negPart are
the one-sided curvature integrals and A is the log-gradient energy. All three
integrals are divided by the shifted background form. The PDE inputs are the
one-sign Sobolev estimate with integration by parts, a second integration
by parts and Cauchy--Schwarz. The same proof applies to either sign. -/
structure Energy (δ C : ℝ) where
  E : ℝ
  posPart : ℝ
  negPart : ℝ
  A : ℝ
  nonneg : 0 ≤ A
  bounded : posPart ≤ C/4 ∨ negPart ≤ C/4
  signed : |posPart-negPart| ≤ C/2 + 2*Real.sqrt A
  parts : A ≤ δ * (posPart + negPart + C + 2*Real.sqrt A)
  change : |E - 1| ≤ δ + C*Real.sqrt A

def modulus (C d : ℝ) : ℝ := d + C*Real.sqrt (2*d*(2*C+2))

theorem Energy.absorb {δ C : ℝ} (f : Energy δ C) (hd : 0 ≤ δ) (hs : δ ≤ 1/4) :
    f.A ≤ 2*δ*(2*C+2) := by
  have hy : 4*Real.sqrt f.A ≤ 2*f.A+2 := by
    nlinarith [sq_nonneg (Real.sqrt f.A - 1), Real.sq_sqrt f.nonneg]
  have hv : f.posPart + f.negPart + C + 2*Real.sqrt f.A ≤ 2*C+2+2*f.A := by
    linarith [one_sign f.bounded f.signed]
  have ha := f.parts.trans (mul_le_mul_of_nonneg_left hv hd)
  linarith [mul_le_mul_of_nonneg_right hs f.nonneg]

theorem Energy.relative {δ C : ℝ} (f : Energy δ C) (hc : 0 ≤ C)
    (hd : 0 ≤ δ) (hs : δ ≤ 1/4) : |f.E - 1| ≤ modulus C δ := by
  exact f.change.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (f.absorb hd hs)) hc))

theorem modulus_zero {d : ℕ → ℝ} (C : ℝ) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun j => modulus C (d j)) atTop (𝓝 0) := by
  have h : Continuous (modulus C) := by unfold modulus; fun_prop
  simpa [modulus, Function.comp_def] using (h.tendsto 0).comp hd

/-- A single test in each of the two min--max comparisons. G is the shifted
background Rayleigh quotient. m is the ratio of squared L² norms. -/
structure Test (δ C : ℝ) extends Energy δ C where
  G : ℝ
  m : ℝ
  pos : 0 ≤ G
  volume : |m-1| ≤ δ

def Test.ray {δ C : ℝ} (v : Test δ C) := v.E*v.G/v.m

theorem Test.compare {δ C : ℝ} (v : Test δ C) (hc : 0 ≤ C)
    (hd : 0 ≤ δ) (hs : δ ≤ 1/4) (he : modulus C δ ≤ 1) :
    (1-modulus C δ)/(1+δ)*v.G ≤ v.ray ∧
      v.ray ≤ (1+modulus C δ)/(1-δ)*v.G := by
  have h := abs_le.mp (v.relative hc hd hs)
  have hm := abs_le.mp v.volume
  have hmp : 0 < v.m := by linarith
  have hG := v.pos
  unfold ray
  constructor
  · rw [div_mul_eq_mul_div]
    exact div_le_div₀ (mul_nonneg (by linarith) hG)
      (mul_le_mul_of_nonneg_right (by linarith) hG) hmp (by linarith)
  · rw [div_mul_eq_mul_div]
    exact div_le_div₀ (mul_nonneg (by linarith) hG)
      (mul_le_mul_of_nonneg_right (by linarith) hG) (by linarith) (by linarith)

/-- The min--max input can be obtained by intersecting a low spectral
subspace of one metric with the high subspace of the other, in both orders. -/
def Comparisons (s : ℕ → Levels) (base : Levels) (d : ℕ → ℝ) (C B : ℝ) : Prop :=
  ∀ k, ∀ᶠ j in atTop, ∃ u v : Test (d j) C,
    base k + B ≤ u.G ∧ u.ray ≤ s j k + B ∧ v.G ≤ base k + B ∧ s j k + B ≤ v.ray

theorem spectral_convergence {s : ℕ → Levels} {base : Levels} {d : ℕ → ℝ}
    {C B : ℝ} (hc : 0 ≤ C) (hd : ∀ j, 0 ≤ d j) (lim : Tendsto d atTop (𝓝 0))
    (input : Comparisons s base d C B) (k : ℕ) :
    Tendsto (fun j => s j k) atTop (𝓝 (base k)) := by
  have he := modulus_zero C lim
  have hlo : Tendsto (fun j => (1-modulus C (d j))/(1+d j)*(base k+B)-B)
      atTop (𝓝 (base k)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub he |>.div
      ((tendsto_const_nhds (x := (1:ℝ))).add lim) (by norm_num)).mul_const
      (base k+B)).sub_const B
  have hhi : Tendsto (fun j => (1+modulus C (d j))/(1-d j)*(base k+B)-B)
      atTop (𝓝 (base k)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).add he |>.div
      ((tendsto_const_nhds (x := (1:ℝ))).sub lim) (by norm_num)).mul_const
      (base k+B)).sub_const B
  have bounds : ∀ᶠ j in atTop,
      (1-modulus C (d j))/(1+d j)*(base k+B)-B ≤ s j k ∧
      s j k ≤ (1+modulus C (d j))/(1-d j)*(base k+B)-B := by
    filter_upwards [input k, lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
      he.eventually (gt_mem_nhds zero_lt_one)] with j h ht hm
    obtain ⟨u,v,hu,hu',hv,hv'⟩ := h
    have hn := hd j
    have hpos : 0 ≤ modulus C (d j) := by unfold modulus; positivity
    constructor
    · apply sub_le_iff_le_add.mpr
      exact (mul_le_mul_of_nonneg_left hu
        (div_nonneg (by linarith) (by positivity))).trans
        ((u.compare hc hn ht.le hm.le).1.trans hu')
    · apply le_sub_iff_add_le.mpr
      exact (hv'.trans (v.compare hc hn ht.le hm.le).2).trans
        (mul_le_mul_of_nonneg_left hv (div_nonneg (by positivity) (by linarith)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

end YauSpectral
