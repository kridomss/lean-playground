module

public import YauPositiveScal.Trace

/-! Proposition on even braid degree, conditional on factor and lift data. -/

@[expose] public section
noncomputable section
namespace YauPositiveScal


/-- R n d P records the existence of a degree-d projective representation
of B_n with nonsolvable first pair and with P equivalent to triviality
of the specified power. The interfaces below only describe small degrees. -/
abbrev Occurs := ℕ → ℕ → Prop → Prop

/-- W lists the first four images. The two summands, ranks and transport
of consecutive image pairs are supplied by the six-strand reduction. -/
def SixImages (d r : ℕ) : Prop :=
  ∃ (W : Fin 4 → Submodule ℂ (Space d)) (V₁ V₂ : Submodule ℂ (Space d))
    (move : Fin 2 → Submodule ℂ (Space d) → Submodule ℂ (Space d)),
    Module.finrank ℂ V₁ = 2 ∧ Disjoint V₁ V₂ ∧ W 0 ≤ V₁ ∧ W 1 ≤ V₁ ∧ W 3 ≤ V₂ ∧
    (∀ i, Module.finrank ℂ (W i) = r) ∧
    move 0 (W 0) = W 1 ∧ move 0 (W 1) = W 2 ∧
    move 1 (W 1) = W 2 ∧ move 1 (W 2) = W 3

theorem six_rank {d r : ℕ} (h : SixImages d r) (hr : 0 < r) : r = 1 := by
  obtain ⟨W,U,V,m,dim,dis,h₀,h₁,h₃,rk,a,b,c,e⟩ := h
  have le := Submodule.finrank_mono h₀
  rw [rk,dim] at le
  by_contra ne
  have h : r = 2 := by omega
  have p := Submodule.eq_of_le_of_finrank_le h₀ (by rw [dim,rk,h])
  have q := Submodule.eq_of_le_of_finrank_le h₁ (by rw [dim,rk,h])
  have t : W 1 = W 2 := a.symm.trans ((congrArg (m 0) (p.trans q.symm)).trans b)
  have s : W 2 = W 3 := c.symm.trans ((congrArg (m 1) t).trans e)
  have sub : U ≤ V := (q.symm.trans (t.trans s)).le.trans h₃
  have zero : U = ⊥ := le_bot_iff.mp (dis le_rfl sub)
  rw [zero,finrank_bot] at dim
  omega

/-- Z expresses scalarity of the central cube. In the negative sign case
a nonscalar cube would give even factors, one carrying a nonsolvable
pair. In the positive sign case the two actions either share a factor of
composite dimension or occupy different factors. -/
def Six (d : ℕ) (P : Prop) : Prop :=
  ∃ Z : Prop, (Z → P) ∧
    ((0 < d ∧ Even d ∧ d ≠ 2 ∧ (¬Z → ∃ a b : ℕ,
      d = a+b ∧ 0 < a ∧ 0 < b ∧ Even a ∧ Even b ∧ (a ≠ 2 ∨ b ≠ 2))) ∨
    ((∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ (a*b ≤ d ∨ a+b ≤ d)) ∧
      (¬Z → d = 4 → ∃ r : ℕ, 0 < r ∧ SixImages d r ∧ (r = 1 → LineCase 6 d P))))

theorem six_strands {d : ℕ} {P : Prop} (hd : d ≤ 4) (h : Six d P) : Bound 6 d P := by
  obtain ⟨Z,kill,neg|pos⟩ := h
  · obtain ⟨h₀,⟨k,hk⟩,hne,split⟩ := neg
    refine ⟨by omega,fun _ => kill ?_⟩
    by_contra hz
    obtain ⟨a,b,eq,ha,hb,⟨i,hi⟩,⟨j,hj⟩,bad⟩ := split hz
    omega
  · obtain ⟨⟨a,b,ha,hb,hc⟩,split⟩ := pos
    have hm := Nat.mul_le_mul ha hb
    have eq : d = 4 := by omega
    by_cases hz : Z
    · exact ⟨by omega,fun _ => kill hz⟩
    obtain ⟨r,hr,images,line⟩ := split hz eq
    exact from_lines (by decide) (line (six_rank images hr))

/-- e is the dimension of a nonsolvable factor for the shorter braid.
r is the complementary dimension, or the rank after normalization.
The rank-two reduction can use the lower bound for all smaller degrees
at the SAME strand number, to justify irreducibility. -/
structure Reductions (R : Occurs) : Prop where
  base : ∀ d P, R 6 d P → d ≤ 4 → Six d P
  step : ∀ n d P, 8 ≤ n → Even n → R n d P → d ≤ n-2 →
    ∃ e r : ℕ, ∃ Q : Prop, R (n-2) e Q ∧ d = e+r ∧ 0 < r ∧
      ((Even r ∧ (r = 2 → AntiPlanes)) ∨
       ((r = 1 → LineCase n d P) ∧
        (r = 2 → d = n-2 → e = n-4 →
          (∀ t T, R n t T → t < d → n-2 ≤ t) → Separated (n/2) d)))

theorem braid_degree {R : Occurs} (H : Reductions R) {n d : ℕ} {P : Prop}
    (hn : 6 ≤ n) (even : Even n) (rep : R n d P) : Bound n d P := by
  induction n using Nat.strong_induction_on generalizing d P with
  | ind n ih =>
    induction d using Nat.strong_induction_on generalizing P with
    | ind d small =>
      by_cases hd : d ≤ n-2
      · by_cases six : n = 6
        · subst n
          exact six_strands hd (H.base d P rep hd)
        obtain ⟨k,hk⟩ := even
        have hn' : 8 ≤ n := by omega
        obtain ⟨e,r,Q,hq,eq,hr,cases⟩ := H.step n d P hn' ⟨k,hk⟩ rep hd
        have he := (ih (n-2) (by omega) (by omega) ⟨k-1,by omega⟩ hq).1
        rcases cases with ⟨⟨a,ha⟩,anti⟩|⟨one,two⟩
        · exact (no_anti_planes (anti (by omega))).elim
        by_cases h₁ : r = 1
        · exact from_lines hn (one h₁)
        have sep := two (by omega) (by omega) (by omega)
          (fun t T ht htd => (small t htd ht).1)
        have := separated_dimension sep
        omega
      · exact ⟨by omega,by intro; omega⟩

end YauPositiveScal
