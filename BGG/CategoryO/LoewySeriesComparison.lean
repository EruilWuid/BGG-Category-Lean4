import BGG.CategoryO.LoewySocleSeries
import Mathlib.RingTheory.Jacobson.Semiprimary

/-! The radical and socle series give the same Loewy length. -/

noncomputable section

namespace BGG.LoewySocleSeries

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Every semisimple submodule lies in the actual socle. -/
theorem semisimple_le_socle (N : Submodule R M) [IsSemisimpleModule R N] :
    N ≤ socle R M := by
  have ht : (⊤ : Submodule R N) ≤ (socle R M).comap N.subtype := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top R N]
    apply sSup_le
    intro Q hQ
    letI : IsSimpleModule R Q := hQ
    let e := Submodule.equivMapOfInjective N.subtype N.subtype_injective Q
    have h : IsSimpleModule R (Q.map N.subtype) := IsSimpleModule.congr e.symm
    exact Submodule.map_le_iff_le_comap.mp (simple_le_socle h)
  have h := Submodule.map_le_iff_le_comap.mpr ht
  simpa only [Submodule.map_top,Submodule.range_subtype] using h

/-- Restricting attention to a submodule inside a semisimple layer puts its
radical inside the lower boundary of that layer. -/
theorem radicalWithin_le_of_semisimple_layer (A B N : Submodule R M) (hNB : N ≤ B)
    (hAB : IsSemisimpleModule R (B ⧸ A.comap B.subtype)) :
    LoewyRadicalSeries.radicalWithin N ≤ A := by
  letI := hAB
  let f := (A.comap B.subtype).mkQ.comp (Submodule.inclusion hNB)
  rintro _ ⟨x,hx,rfl⟩
  have he := LinearMap.mem_ker.mp (IsSemisimpleModule.jacobson_le_ker R R N _ f hx)
  have hz : (A.comap B.subtype).mkQ (Submodule.inclusion hNB x) = 0 := he
  exact (Submodule.Quotient.mk_eq_zero (A.comap B.subtype)).mp hz

/-- A semisimple layer over a smaller boundary maps into the next socle step
over any boundary containing the smaller one. -/
theorem le_socleAbove_of_semisimple_layer (A B Q : Submodule R M) (hAQ : A ≤ Q)
    (hAB : IsSemisimpleModule R (B ⧸ A.comap B.subtype)) :
    B ≤ socleAbove Q := by
  letI := hAB
  let g := Q.mkQ.comp B.subtype
  have h : A.comap B.subtype ≤ g.ker := by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero Q).mpr (hAQ hx)
  let f := (A.comap B.subtype).liftQ g h
  haveI : IsSemisimpleModule R f.range :=
    IsSemisimpleModule.of_surjective f.rangeRestrict
      (fun ⟨_,x,hx⟩ => ⟨x,Subtype.ext hx⟩)
  intro x hx
  apply semisimple_le_socle f.range
  exact ⟨(A.comap B.subtype).mkQ ⟨x,hx⟩,rfl⟩

/-- The radical series is zero at step n exactly when the increasing socle series
is the whole module at step n. -/
theorem radicalSeries_eq_bot_iff_socleSeries_eq_top [IsArtinian R M] (n : ℕ) :
    LoewyRadicalSeries.series R M n = ⊥ ↔ series R M n = ⊤ := by
  constructor
  · intro hn
    have h (j : ℕ) (hj : j ≤ n) : LoewyRadicalSeries.series R M (n-j) ≤ series R M j := by
      induction j with
      | zero =>
        change LoewyRadicalSeries.series R M (n-0) ≤ ⊥
        rw [Nat.sub_zero,hn]
      | succ j ih =>
        have hstep : n-(j+1)+1 = n-j := by omega
        change LoewyRadicalSeries.series R M (n-(j+1)) ≤ socleAbove (series R M j)
        apply le_socleAbove_of_semisimple_layer
          (LoewyRadicalSeries.series R M (n-(j+1)+1))
        · rw [hstep]
          exact ih (by omega)
        · exact LoewyRadicalSeries.layer_semisimple (n-(j+1))
    exact top_unique (by simpa only [Nat.sub_self,LoewyRadicalSeries.series] using h n le_rfl)
  · intro hn
    have h (j : ℕ) (hj : j ≤ n) : LoewyRadicalSeries.series R M j ≤ series R M (n-j) := by
      induction j with
      | zero =>
        change ⊤ ≤ series R M (n-0)
        rw [Nat.sub_zero,hn]
      | succ j ih =>
        have hstep : n-(j+1)+1 = n-j := by omega
        change LoewyRadicalSeries.radicalWithin (LoewyRadicalSeries.series R M j) ≤ series R M (n-(j+1))
        apply radicalWithin_le_of_semisimple_layer _
          (series R M (n-(j+1)+1))
        · rw [hstep]
          exact ih (by omega)
        · exact layer_semisimple (n-(j+1))
    exact bot_unique (by simpa only [Nat.sub_self,series] using h n le_rfl)

end BGG.LoewySocleSeries
