import BGG.CategoryO.ExtCompositionSupport
import Mathlib.LinearAlgebra.Projection

/-! A partition of simple labels with no crossing Ext-one edges splits each object. -/
noncomputable section
namespace BGG.ExtLinkagePartition
open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular
open StandardFiltrationCriterion
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
attribute [local instance] VermaHigherExtBounds.linkage_noetherian
  VermaHigherExtBounds.linkage_enoughProjectives VermaHigherExtBounds.linkage_hasExt
set_option maxHeartbeats 3200000

private theorem multiplicity_of_surjection {M N : Type u}
    [AddCommGroup M] [Module K M] [Module U M] [IsScalarTower K U M] [SMulCommClass U K M]
    [AddCommGroup N] [Module K N] [Module U N] [IsScalarTower K U N] [SMulCommClass U K N]
    (hm : IsInCategoryO K L H (nPos H Δ) M) (hn : IsInCategoryO K L H (nPos H Δ) N)
    (f : M →ₗ[U] N) (hf : Function.Surjective f) :
    characterMultiplicity H Δ hm = characterMultiplicity H Δ (hm.submodule f.ker) +
      characterMultiplicity H Δ hn := by
  rw [characterMultiplicity_submodule_add_quotient H Δ hm f.ker,
    ProjectiveMultiplicity.characterMultiplicity_equiv H Δ (hm.quotient f.ker) hn
      (f.quotKerEquivOfSurjective hf)]

private theorem split_off_opposite {M : Type u}
    [AddCommGroup M] [Module K M] [Module U M] [IsScalarTower K U M] [SMulCommClass U K M]
    (hm : IsInCategoryO K L H (nPos H Δ) M) (Q : Submodule U M) (A B : Submodule U Q)
    (hc : IsCompl A B) (ν : H →ₗ[K] K) (e : (M ⧸ Q) ≃ₗ[U] Verma.SimpleQuotient H Δ ν)
    (hz : Subsingleton (Ext (NativeVermaExtensions.simpleObj H Δ ν)
      (criterionObj H Δ ((hm.submodule Q).submodule B)) 1)) :
    ∃ P T : Submodule U M, IsCompl P T ∧
      characterMultiplicity H Δ (hm.submodule P) =
        characterMultiplicity H Δ ((hm.submodule Q).submodule A) + Finsupp.single ν 1 ∧
      characterMultiplicity H Δ (hm.submodule T) = characterMultiplicity H Δ ((hm.submodule Q).submodule B) := by
  let hQ := hm.submodule Q
  let hB := hQ.submodule B
  let E := (Submodule.prodEquivOfIsCompl A B hc).symm
  let p : Q →ₗ[U] B := (LinearMap.snd U A B).comp E.toLinearMap
  have hp (x : B) : p x.val = x := by
    change (E x.val).2 = x
    dsimp only [E]
    rw [Submodule.prodEquivOfIsCompl_symm_apply_right]
  have hpker : p.ker = A := by
    ext x
    rw [LinearMap.mem_ker]
    exact Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero A B hc
  let S := submoduleSequence H Δ hm Q
  let Y := criterionObj H Δ hB
  let f : S.X₁ ⟶ Y := ObjectProperty.homMk (ModuleCat.ofHom p)
  let e' : S.X₃ ≅ NativeVermaExtensions.simpleObj H Δ ν := ObjectProperty.isoMk _ e.toModuleIso
  letI := hz
  have hz' : Subsingleton (Ext S.X₃ Y 1) := StandardFiltration.ext_subsingleton_of_iso e'.symm Y 1
  obtain ⟨g,hg⟩ := ExtCompositionSupport.exists_hom_extension (submoduleSequence_shortExact H Δ hm Q) Y hz' f
  let r : M →ₗ[U] B := g.hom.hom
  let i : B →ₗ[U] M := Q.subtype.comp B.subtype
  have hr (x : B) : r (i x) = x := by
    have heq := congrArg (fun m => m.hom.hom x.val) hg
    exact heq.trans (hp x)
  let t := i.comp r
  have ht : IsIdempotentElem t := by
    show t * t = t
    ext x
    change i (r (i (r x))) = i (r x)
    rw [hr]
  have hi : Function.Injective i := Q.subtype_injective.comp B.subtype_injective
  have hronto : Function.Surjective r := fun x => ⟨i x,hr x⟩
  have htrange : t.range = i.range := by
    change LinearMap.range (i.comp r) = _
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hronto, Submodule.map_top]
  have htker : t.ker = r.ker := by
    ext x
    simp only [t, LinearMap.mem_ker, LinearMap.comp_apply, ← i.map_zero, hi.eq_iff]
  have hcompl := (LinearMap.IsIdempotentElem.isCompl ht).symm
  rw [htrange,htker] at hcompl
  refine ⟨r.ker,i.range,hcompl,?_,?_⟩
  · have hM := multiplicity_of_surjection H Δ hm hB r hronto
    have hQ' := multiplicity_of_surjection H Δ hQ hB p (fun x => ⟨x.val,hp x⟩)
    rw [congrArg (fun S : Submodule U Q => characterMultiplicity H Δ (hQ.submodule S)) hpker] at hQ'
    have hM' := characterMultiplicity_submodule_add_quotient H Δ hm Q
    have hs := (ProjectiveMultiplicity.characterMultiplicity_equiv H Δ (hm.quotient Q)
      (Verma.simpleQuotient_isInCategoryO H Δ ν) e).trans (characterMultiplicity_simple H Δ ν)
    rw [hQ',hs] at hM'
    apply add_right_cancel (b := characterMultiplicity H Δ hB)
    rw [← hM,hM']
    abel
  · exact ProjectiveMultiplicity.characterMultiplicity_equiv H Δ (hm.submodule i.range) hB
      (LinearEquiv.ofInjective i hi).symm

/-- Complementary groups of simple labels split all finite-length objects when the first extensions across them vanish. -/
theorem exists_complementary_supports (p : (H →ₗ[K] K) → Prop)
    (hcross : ∀ μ ν, (p μ ∧ ¬ p ν) ∨ (¬ p μ ∧ p ν) →
      Subsingleton (Ext (NativeVermaExtensions.simpleObj H Δ μ) (NativeVermaExtensions.simpleObj H Δ ν) 1))
    {M : Type u} [AddCommGroup M] [Module K M] [Module U M] [IsScalarTower K U M]
    [SMulCommClass U K M] (hm : IsInCategoryO K L H (nPos H Δ) M) :
    ∃ P Q : Submodule U M, IsCompl P Q ∧
      (∀ ν, 0 < characterMultiplicity H Δ (hm.submodule P) ν → p ν) ∧
      (∀ ν, 0 < characterMultiplicity H Δ (hm.submodule Q) ν → ¬ p ν) := by
  have aux : ∀ {M : Type u} [AddCommGroup M] [Module U M], IsFiniteLength U M →
      ∀ [Module K M] [IsScalarTower K U M] [SMulCommClass U K M],
      ∀ hm : IsInCategoryO K L H (nPos H Δ) M, ∃ P Q : Submodule U M, IsCompl P Q ∧
        (∀ ν, 0 < characterMultiplicity H Δ (hm.submodule P) ν → p ν) ∧
        (∀ ν, 0 < characterMultiplicity H Δ (hm.submodule Q) ν → ¬ p ν) := by
    intro M _ _ hM
    induction hM with
    | @of_subsingleton N _ _ hs =>
      intro _ _ _ hm
      refine ⟨⊥,⊤,isCompl_bot_top,?_,?_⟩
      · intro ν hpos
        have hz := (hm.submodule (⊥ : Submodule U N)).formalCharacter_eq_zero_iff H Δ
        have hmz := characterMultiplicity_eq_list_sum H Δ (hm.submodule (⊥ : Submodule U N)) []
          (hz.mpr inferInstance)
        simp [hmz] at hpos
      · intro ν hpos
        have hz := (hm.submodule (⊤ : Submodule U N)).formalCharacter_eq_zero_iff H Δ
        have hmz := characterMultiplicity_eq_list_sum H Δ (hm.submodule (⊤ : Submodule U N)) []
          (hz.mpr inferInstance)
        simp [hmz] at hpos
    | @of_simple_quotient M _ _ Q _ _ ih =>
      intro _ _ _ hm
      obtain ⟨A,B,hc,hA,hB⟩ := ih (hm.submodule Q)
      obtain ⟨ν,⟨e⟩⟩ := (hm.quotient Q).exists_simpleQuotient_equiv H Δ
      by_cases hν : p ν
      · have hz := ExtCompositionSupport.ext_subsingleton_of_target_support H Δ
          (NativeVermaExtensions.simpleObj H Δ ν) 1 ((hm.submodule Q).submodule B)
          (fun η hη => hcross ν η (Or.inl ⟨hν,hB η hη⟩))
        obtain ⟨P,T,hPT,hP,hT⟩ := split_off_opposite H Δ hm Q A B hc ν e hz
        refine ⟨P,T,hPT,?_,fun η hη => hB η (by simpa only [hT] using hη)⟩
        intro η hη
        by_cases he : η = ν
        · exact he.symm ▸ hν
        · rw [hP,Finsupp.add_apply,Finsupp.single_eq_of_ne he,add_zero] at hη
          exact hA η hη
      · have hz := ExtCompositionSupport.ext_subsingleton_of_target_support H Δ
          (NativeVermaExtensions.simpleObj H Δ ν) 1 ((hm.submodule Q).submodule A)
          (fun η hη => hcross ν η (Or.inr ⟨hν,hA η hη⟩))
        obtain ⟨T,P,hTP,hT,hP⟩ := split_off_opposite H Δ hm Q B A hc.symm ν e hz
        refine ⟨P,T,hTP.symm,fun η hη => hA η (by simpa only [hP] using hη),?_⟩
        intro η hη
        by_cases he : η = ν
        · exact he.symm ▸ hν
        · rw [hT,Finsupp.add_apply,Finsupp.single_eq_of_ne he,add_zero] at hη
          exact hB η hη
  exact aux (hm.isFiniteLength H Δ) hm

end BGG.ExtLinkagePartition
