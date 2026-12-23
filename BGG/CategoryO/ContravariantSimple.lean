import BGG.CategoryO.ContravariantDualMap

noncomputable section
namespace BGG
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local instance : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
variable {M : Type u} [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

/-- A nondegenerate contravariant object with a compulsory simple factor of multiplicity one is simple. -/
theorem isSimple_of_contravariant_multiplicity [Nontrivial M]
    (hM : IsInCategoryO K L H (nPos H Δ) M)
    (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
    (B : LinearMap.BilinForm K M) (hB : IsContravariant τ B) (hnd : B.Nondegenerate)
    (lam : H →ₗ[K] K) (hmult : characterMultiplicity H Δ hM lam = 1)
    (hsub : ∀ S : Submodule (UniversalEnvelopingAlgebra K L) M, S ≠ ⊥ →
      characterMultiplicity H Δ (hM.submodule S) lam = 1) :
    IsSimpleModule (UniversalEnvelopingAlgebra K L) M := by
  classical
  letI := (isFiniteLength_iff_isNoetherian_isArtinian.mp (hM.isFiniteLength H Δ)).2
  obtain ⟨S,hS⟩ := IsAtomic.exists_atom (Submodule (UniversalEnvelopingAlgebra K L) M)
  letI : IsSimpleModule (UniversalEnvelopingAlgebra K L) S := isSimpleModule_iff_isAtom.mpr hS
  obtain ⟨ν,⟨e⟩⟩ := (hM.submodule S).exists_simpleQuotient_equiv H Δ
  have he : characterMultiplicity H Δ (hM.submodule S) = Finsupp.single ν (1:ℤ) := by
    rw [ProjectiveMultiplicity.characterMultiplicity_equiv H Δ (hM.submodule S)
      (Verma.simpleQuotient_isInCategoryO H Δ ν) e, characterMultiplicity_simple]
  have hν : ν = lam := by
    have hs := hsub S hS.ne_bot
    rw [he] at hs
    by_contra hn
    simp [Finsupp.single_apply, hn] at hs
  subst ν
  let i : Verma.SimpleQuotient H Δ lam →ₗ[UniversalEnvelopingAlgebra K L] M :=
    S.subtype.comp e.symm.toLinearMap
  have hi : Function.Injective i := S.subtype_injective.comp e.symm.injective
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := Verma.simpleLieRingModule H Δ lam
  letI := Verma.simpleLieModule H Δ lam
  letI := τ.dualLieRingModule (M:=M)
  letI := τ.dualLieModule (M:=M)
  letI := τ.weightDualEnvelopingModule (M:=M) H (adjoint_weightSemisimple H)
  letI := τ.dualLieRingModule (M:=Verma.SimpleQuotient H Δ lam)
  letI := τ.dualLieModule (M:=Verma.SimpleQuotient H Δ lam)
  let W := τ.weightDualSubmodule (M:=Verma.SimpleQuotient H Δ lam) H (adjoint_weightSemisimple H)
  letI := τ.weightDualEnvelopingModule (M:=Verma.SimpleQuotient H Δ lam) H (adjoint_weightSemisimple H)
  obtain ⟨d⟩ := Verma.simpleQuotient_dual_equiv H Δ τ hτ lam
  let f : M →ₗ[UniversalEnvelopingAlgebra K L] Verma.SimpleQuotient H Δ lam :=
    d.toLinearMap.comp ((τ.weightDualEnvelopingMap H (adjoint_weightSemisimple H)
      (envelopingLinearMapToLie i)).comp (hB.toWeightDual H (adjoint_weightSemisimple H) hM.2.1))
  have hf : f ≠ 0 := by
    intro hf
    have hz : ∀ v w, B v (i w) = 0 := by
      intro v w
      have hh := LinearMap.congr_fun hf v
      have hh' : ((τ.weightDualEnvelopingMap H (adjoint_weightSemisimple H)
          (envelopingLinearMapToLie i)).comp
          (hB.toWeightDual H (adjoint_weightSemisimple H) hM.2.1)) v = 0 :=
        d.injective (hh.trans (map_zero d).symm)
      exact congrArg (fun z : W => z.val w) hh'
    have iz : i (Verma.simpleGenerator H Δ lam) = 0 := hnd.2 _ (fun v => hz v _)
    exact Verma.simpleGenerator_ne_zero H Δ lam (hi (iz.trans (map_zero i).symm))
  letI := Verma.simpleQuotient_isSimple H Δ lam
  have hsur := LinearMap.surjective_of_ne_zero hf
  have hq : characterMultiplicity H Δ (hM.quotient f.ker) lam = 1 := by
    rw [ProjectiveMultiplicity.characterMultiplicity_equiv H Δ (hM.quotient f.ker)
      (Verma.simpleQuotient_isInCategoryO H Δ lam) (f.quotKerEquivOfSurjective hsur),
      characterMultiplicity_simple, Finsupp.single_eq_same]
  have hker : f.ker = ⊥ := by
    by_contra hn
    have hs := hsub f.ker hn
    have ha := congrArg (fun c => c lam)
      (characterMultiplicity_submodule_add_quotient H Δ hM f.ker)
    simp only [Finsupp.add_apply] at ha
    omega
  exact IsSimpleModule.congr (LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hker,hsur⟩)

namespace Verma

/-- A nonzero actual submodule on a regular antidominant orbit is simple if it carries a nondegenerate contravariant form. -/
theorem regularAntidominant_submodule_simple_of_form {lam : H →ₗ[K] K}
    (hlam : Weight.RegularAntidominantIntegral H Δ lam) (w : (rootSystem H).weylGroup)
    (S : Submodule (UniversalEnvelopingAlgebra K L) (Space H Δ (Center.dotAction H Δ w.val lam)))
    (hS : S ≠ ⊥) (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
    (B : LinearMap.BilinForm K S) (hB : IsContravariant τ B) (hnd : B.Nondegenerate) :
    IsSimpleModule (UniversalEnvelopingAlgebra K L) S := by
  letI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS
  have hO := isInCategoryO H Δ (Center.dotAction H Δ w.val lam)
  apply isSimple_of_contravariant_multiplicity H Δ (hO.submodule S) τ hτ B hB hnd lam
    (regularAntidominant_submodule_multiplicity H Δ hlam w S hS)
  intro Q hQ
  let f := S.subtype.comp Q.subtype
  have hf : Function.Injective f := S.subtype_injective.comp Q.subtype_injective
  have hr : f.range ≠ ⊥ := by
    intro hr
    apply hQ
    apply le_bot_iff.mp
    intro v hv
    have hz : f ⟨v,hv⟩ = 0 := by
      have hm : f ⟨v,hv⟩ ∈ f.range := LinearMap.mem_range_self _ _
      rw [hr] at hm
      exact hm
    exact congrArg Subtype.val (hf (hz.trans (map_zero f).symm))
  have he := ProjectiveMultiplicity.characterMultiplicity_equiv H Δ
    ((hO.submodule S).submodule Q) (hO.submodule f.range) (LinearEquiv.ofInjective f hf)
  rw [he]
  exact regularAntidominant_submodule_multiplicity H Δ hlam w f.range hr

end Verma
end BGG



