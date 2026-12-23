import BGG.CategoryO.ContravariantDualMap
import Mathlib.RingTheory.Artinian.Module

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

/-- A nondegenerate contravariant object with all composition multiplicities at most one is semisimple. -/
theorem isSemisimple_of_contravariant_multiplicity
    (hM : IsInCategoryO K L H (nPos H Δ) M)
    (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
    (B : LinearMap.BilinForm K M) (hB : IsContravariant τ B) (hnd : B.Nondegenerate)
    (hmult : ∀ lam : H →ₗ[K] K, characterMultiplicity H Δ hM lam ≤ 1) :
    IsSemisimpleModule (UniversalEnvelopingAlgebra K L) M := by
  classical
  letI := (isFiniteLength_iff_isNoetherian_isArtinian.mp (hM.isFiniteLength H Δ)).2
  apply (IsArtinian.isSemisimpleModule_iff_jacobson _ _).mpr
  by_contra hr
  obtain ⟨S,hS,hSle⟩ := (eq_bot_or_exists_atom_le
    (Module.jacobson (UniversalEnvelopingAlgebra K L) M)).resolve_left hr
  letI : IsSimpleModule (UniversalEnvelopingAlgebra K L) S := isSimpleModule_iff_isAtom.mpr hS
  obtain ⟨lam,⟨e⟩⟩ := (hM.submodule S).exists_simpleQuotient_equiv H Δ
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
  have hSker : S ≤ f.ker := hSle.trans (IsSemisimpleModule.jacobson_le_ker
    (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L) M
    (Verma.SimpleQuotient H Δ lam) f)
  let ik : Verma.SimpleQuotient H Δ lam →ₗ[UniversalEnvelopingAlgebra K L] f.ker :=
    i.codRestrict f.ker (fun v => hSker (by exact (e.symm v).property))
  have hik : Function.Injective ik := by
    intro v w he
    have hh : i v = i w := congrArg (fun z : f.ker => (z : M)) he
    exact hi hh
  have hkle := characterMultiplicity_le_of_injective H Δ
    (Verma.simpleQuotient_isInCategoryO H Δ lam) (hM.submodule f.ker) ik hik lam
  rw [characterMultiplicity_simple,Finsupp.single_eq_same] at hkle
  have ha := congrArg (fun c => c lam)
    (characterMultiplicity_submodule_add_quotient H Δ hM f.ker)
  simp only [Finsupp.add_apply] at ha
  have hm := hmult lam
  omega

end BGG
