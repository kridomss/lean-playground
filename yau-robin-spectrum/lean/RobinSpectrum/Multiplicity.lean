module

public import RobinSpectrum.Scale

/-! Mass intervals at multiple levels and the fixed-energy calculation. -/

@[expose] public section
noncomputable section
namespace RobinSpectrum


open Filter Topology

abbrev Mass := Set.Icc (0:ℝ) 1

/-- The graph encodes all allowed cuts, including arbitrary subspaces
of the last eigenspace. Compactness in the mass variable closes both projections. -/
theorem mass_interval {a b : ℝ} (hab : a ≤ b) (G : Set (ℝ × Mass)) (closed : IsClosed G)
    (exists_mass : ∀ x ∈ Set.Icc a b, ∃ y, (x,y) ∈ G)
    (between : ∀ x ∈ Set.Icc a b, ∀ y z : Mass, (x,y) ∈ G → (x,z) ∈ G →
      ∀ w : Mass, y.val ≤ w.val → w.val ≤ z.val → (x,w) ∈ G)
    (left : ∀ y : Mass, (a,y) ∈ G → y.val < 1/2)
    (right : ∀ y : Mass, (b,y) ∈ G → 1/2 < y.val) :
    ∃ x ∈ Set.Ioo a b, ∃ w : Mass, (x,w) ∈ G ∧ w.val = 1/2 := by
  let L := G ∩ {p : ℝ × Mass | p.2.val ≤ 1/2}
  let U := G ∩ {p : ℝ × Mass | 1/2 ≤ p.2.val}
  have hc : Continuous (fun p : ℝ × Mass => p.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  have cl : IsClosed (Prod.fst '' L) :=
    isClosedMap_fst_of_compactSpace _ (closed.inter (isClosed_le hc continuous_const))
  have cu : IsClosed (Prod.fst '' U) :=
    isClosedMap_fst_of_compactSpace _ (closed.inter (isClosed_le continuous_const hc))
  have cover : Set.Icc a b ⊆ Prod.fst '' L ∪ Prod.fst '' U := by
    intro x hx
    obtain ⟨y,hy⟩ := exists_mass x hx
    rcases le_total y.val (1/2) with e|e
    · exact Or.inl ⟨(x,y),⟨hy,e⟩,rfl⟩
    · exact Or.inr ⟨(x,y),⟨hy,e⟩,rfl⟩
  have ha := Set.left_mem_Icc.mpr hab
  have hb := Set.right_mem_Icc.mpr hab
  obtain ⟨u,hu⟩ := exists_mass a ha
  obtain ⟨v,hv⟩ := exists_mass b hb
  obtain ⟨x,hx,hl,hr⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc _ _ cl cu cover
    ⟨a,ha,(a,u),⟨hu,(left u hu).le⟩,rfl⟩ ⟨b,hb,(b,v),⟨hv,(right v hv).le⟩,rfl⟩
  obtain ⟨⟨t,y⟩,⟨hy,hle⟩,et⟩ := hl
  obtain ⟨⟨s,z⟩,⟨hz,hge⟩,es⟩ := hr
  change t = x at et
  change s = x at es
  subst t s
  let w : Mass := ⟨1/2,by constructor <;> norm_num⟩
  have hw := between x hx y z hy hz w hle hge
  have l : a < x := lt_of_le_of_ne hx.1 (by intro e; subst x; exact (left w hw).ne rfl)
  have r : x < b := lt_of_le_of_ne hx.2 (by intro e; subst x; exact (right w hw).ne rfl)
  exact ⟨x,⟨l,r⟩,w,hw,rfl⟩

/-- At fixed energy, the Green identity forces every coefficient away
from the resonant Dirichlet eigenspace to vanish in the weak limit. -/
theorem fixed_energy_coefficient {Λ D c : ℝ} {u b : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 c)) (hb : Tendsto b atTop (𝓝 0))
    (green : ∀ n, (Λ-D)*u n = b n) : Λ = D ∨ c = 0 := by
  have h : (Λ-D)*c = 0 :=
    tendsto_nhds_unique ((hu.const_mul (Λ-D)).congr' (Eventually.of_forall green)) hb
  exact (mul_eq_zero.mp h).imp_left sub_eq_zero.mp

theorem resonant_limit {a normal trace : ℕ → ℝ} {energy : ℝ}
    (orth : ∀ n, trace n = 0) (robin : ∀ n, normal n = -a n * trace n)
    (green : Tendsto normal atTop (𝓝 energy)) : energy = 0 := by
  have e : normal = fun _ => 0 := funext fun n => by rw [robin,orth,mul_zero]
  rw [e] at green
  exact tendsto_nhds_unique green tendsto_const_nhds

end RobinSpectrum
