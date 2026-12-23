import BGG.CategoryO.CentralHomFull
import BGG.CategoryO.CentralHomFree

/-! Finite free presentations give essential surjectivity of the Hom representation. -/
noncomputable section
namespace BGG.CategoryO
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
local instance : HasFiniteBiproducts (CentralCategory H Δ χ) :=
  Abelian.hasFiniteBiproducts (C:=CentralCategory H Δ χ)

/-- A finite-dimensional target module is the Hom image of an actual cokernel object. -/
theorem centralHomFunctor_essSurj_finite (P : CentralCategory H Δ χ) [Projective P]
    (hFull : (centralHomFunctor H Δ χ P).Full)
    (M : ModuleCat.{u} (End P)ᵐᵒᵖ)
    (hM : letI : Module K M := Module.compHom M (algebraMap K (End P)ᵐᵒᵖ)
      Module.Finite K M) :
    ∃ X : CentralCategory H Δ χ, Nonempty ((centralHomFunctor H Δ χ P).obj X ≅ M) := by
  let F := centralHomFunctor H Δ χ P
  letI : F.Full := hFull
  letI := centralFiniteModule_finitelyPresented H Δ χ P M hM
  obtain ⟨n,m,f,g,hf,hgf⟩ := Module.FinitePresentation.exists_fin' (End P)ᵐᵒᵖ M
  let Sₙ : CentralCategory H Δ χ := ⨁ fun _ : Fin n => P
  let Sₘ : CentralCategory H Δ χ := ⨁ fun _ : Fin m => P
  let eN := centralHomFreeEquiv H Δ χ P n
  let eM := centralHomFreeEquiv H Δ χ P m
  let en : F.obj Sₙ ≅ ModuleCat.of (End P)ᵐᵒᵖ (Fin n → (End P)ᵐᵒᵖ) := eN.toModuleIso
  let em : F.obj Sₘ ≅ ModuleCat.of (End P)ᵐᵒᵖ (Fin m → (End P)ᵐᵒᵖ) := eM.toModuleIso
  let a : F.obj Sₘ ⟶ F.obj Sₙ := em.hom ≫ ModuleCat.ofHom g ≫ en.inv
  let d : Sₘ ⟶ Sₙ := F.preimage a
  have hd : F.map d = a := F.map_preimage a
  let p : F.obj Sₙ ⟶ M := en.hom ≫ ModuleCat.ofHom f
  have hp (x : F.obj Sₙ) : p.hom x = f (eN x) := rfl
  have hm (y : F.obj Sₘ) : (F.map d).hom y = eN.symm (g (eM y)) := by rw [hd]; rfl
  have hex : Function.Exact (F.map d).hom p.hom := by
    intro x
    rw [hp]
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := (hgf (eN x)).mp hx
      refine ⟨eM.symm y, ?_⟩
      exact (hm (eM.symm y)).trans (by rw [eM.apply_symm_apply, hy]; exact eN.symm_apply_apply x)
    · rintro ⟨y,hy⟩
      rw [← hy, hm, eN.apply_symm_apply]
      exact hgf.apply_apply_eq_zero (eM y)
  have hps : Function.Surjective p.hom := hf.comp eN.surjective
  let hc := ModuleCat.isColimitCokernelCofork (F.map d) p hex hps
  letI : PreservesColimit (parallelPair d 0) F :=
    Functor.PreservesHomology.preservesCokernel F d
  refine ⟨cokernel d, ⟨(PreservesCokernel.iso F d) ≪≫ ?_⟩⟩
  exact IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (F.map d)) hc

variable [IsAlgClosed K]

/-- Essential surjectivity is instantiated at the actual Weyl-orbit projective generator. -/
theorem centralGeneratorHom_essSurj_finite (μ : H →ₗ[K] K)
    (M : ModuleCat.{u} (End (centralGenerator H Δ μ))ᵐᵒᵖ)
    (hM : letI : Module K M := Module.compHom M (algebraMap K (End (centralGenerator H Δ μ))ᵐᵒᵖ)
      Module.Finite K M) :
    ∃ X : CentralCategory H Δ (Center.centralCharacter H Δ μ),
      Nonempty ((centralHomFunctor H Δ (Center.centralCharacter H Δ μ)
        (centralGenerator H Δ μ)).obj X ≅ M) :=
  centralHomFunctor_essSurj_finite H Δ (Center.centralCharacter H Δ μ)
    (centralGenerator H Δ μ) (centralGeneratorHom_full H Δ μ) M hM

end BGG.CategoryO


