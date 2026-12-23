import BGG.CategoryO.StandardFiltrationSummandReduction

set_option maxHeartbeats 4000000
noncomputable section
namespace BGG.StandardFiltration
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L M N : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]

/-- Each direct factor of a Verma-filtered category-O module has an actual Verma flag. -/
theorem product_factors (F : VermaFiltration (M:=M × N) H Δ)
    (hM : IsInCategoryO K L H (nPos H Δ) M)
    (hN : IsInCategoryO K L H (nPos H Δ) N) :
    Nonempty (VermaFiltration (M:=M) H Δ) ∧ Nonempty (VermaFiltration (M:=N) H Δ) := by
  classical
  generalize hn : F.length = n
  induction n using Nat.strong_induction_on generalizing M N with
  | h n ih =>
    by_cases hz : n = 0
    · have hp (p : M × N) : p = 0 := by
        have hm := F.mem_final p
        rw [hn,hz,F.zero] at hm
        exact hm
      letI : Subsingleton M := ⟨fun x y => by
        have hx := congrArg Prod.fst (hp (x,0))
        have hy := congrArg Prod.fst (hp (y,0))
        exact hx.trans hy.symm⟩
      letI : Subsingleton N := ⟨fun x y => by
        have hx := congrArg Prod.snd (hp (0,x))
        have hy := congrArg Prod.snd (hp (0,y))
        exact hx.trans hy.symm⟩
      exact ⟨⟨ofSubsingleton⟩,⟨ofSubsingleton⟩⟩
    letI : PartialOrder (H →ₗ[K] K) := rootWeightOrder Δ
    have hne : (Set.range F.label).Nonempty := ⟨F.label ⟨0,by omega⟩,⟨⟨0,by omega⟩,rfl⟩⟩
    obtain ⟨μ,hμ,hmax⟩ := (Set.finite_range F.label).exists_maximal hne
    obtain ⟨i,rfl⟩ := hμ
    have hmax' : ∀ j : Fin F.length,
        WeightLE (k:=K) (fun k : Δ.support => (rootSystem H).root k) (F.label i) (F.label j) →
        F.label i = F.label j := fun j hj => le_antisymm hj (hmax ⟨j,rfl⟩ hj)
    obtain ⟨p,hp,hwt⟩ := F.label_occurs H Δ (hM.prod hN) i
    have hhw := F.highest_of_maximal_label H Δ (F.label i) hmax' p hwt
    by_cases hx : p.1 ≠ 0
    · have hv : HighestWeightQuotient.IsHighestWeight H (nPos H Δ) (F.label i) p.1 :=
        ⟨fun x => congrArg Prod.fst (hhw.1 x), fun x => congrArg Prod.fst (hhw.2 x)⟩
      let f := HighestWeightQuotient.lift H (nPos H Δ) (F.label i) hv
      have hf : f ≠ 0 := by
        intro he
        exact hx ((HighestWeightQuotient.lift_generator H (nPos H Δ) (F.label i) hv).symm.trans
          (LinearMap.congr_fun he _))
      obtain ⟨hinj,G,hG⟩ := F.quotient_prod_of_maximal_verma H Δ (F.label i) hmax' f hf
      obtain ⟨⟨G₁⟩,h₂⟩ := ih G.length (by omega) G (hM.quotient f.range) hN rfl
      exact ⟨⟨append f.range (single (F.label i) (LinearEquiv.ofInjective f hinj).symm) G₁⟩,h₂⟩
    · have hy : p.2 ≠ 0 := by
        intro he
        exact hp (Prod.ext (not_ne_iff.mp hx) he)
      have hv : HighestWeightQuotient.IsHighestWeight H (nPos H Δ) (F.label i) p.2 :=
        ⟨fun x => congrArg Prod.snd (hhw.1 x), fun x => congrArg Prod.snd (hhw.2 x)⟩
      let f := HighestWeightQuotient.lift H (nPos H Δ) (F.label i) hv
      have hf : f ≠ 0 := by
        intro he
        exact hy ((HighestWeightQuotient.lift_generator H (nPos H Δ) (F.label i) hv).symm.trans
          (LinearMap.congr_fun he _))
      let F' := F.transport (LinearEquiv.prodComm (UniversalEnvelopingAlgebra K L) M N)
      obtain ⟨hinj,G,hG⟩ := F'.quotient_prod_of_maximal_verma H Δ (F.label i) hmax' f hf
      have hlen : F'.length = F.length := rfl
      obtain ⟨⟨G₁⟩,h₂⟩ := ih G.length (by omega) G (hN.quotient f.range) hM rfl
      exact ⟨h₂,⟨append f.range (single (F.label i) (LinearEquiv.ofInjective f hinj).symm) G₁⟩⟩
end BGG.StandardFiltration

