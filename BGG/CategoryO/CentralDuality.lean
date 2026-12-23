import BGG.CategoryO.CentralProjectionHom
import BGG.CategoryO.RegularBlockDimension
import BGG.CategoryO.DualityCharacter
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Unique

noncomputable section
namespace BGG.CentralDuality
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CategoryO
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local instance : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
set_option maxHeartbeats 1600000

/-- Membership in a generalized central block is detected by its actual composition factors. -/
theorem generalized_iff_factors {M : Type u} [AddCommGroup M] [Module K M]
    [Module (UniversalEnvelopingAlgebra K L) M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
    (hM : IsInCategoryO K L H (nPos H Δ) M) (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) :
    HasGeneralizedCentralCharacter χ M ↔
      ∀ ν, 0 < characterMultiplicity H Δ hM ν → Center.centralCharacter H Δ ν = χ := by
  constructor
  · exact RegularBlockDimension.centralCharacter_of_positive_multiplicity H Δ hM χ
  ·
    have aux : ∀ {Y : Type u} [AddCommGroup Y] [Module (UniversalEnvelopingAlgebra K L) Y],
        IsFiniteLength (UniversalEnvelopingAlgebra K L) Y →
        ∀ [Module K Y] [IsScalarTower K (UniversalEnvelopingAlgebra K L) Y]
          [SMulCommClass (UniversalEnvelopingAlgebra K L) K Y],
        ∀ hY : IsInCategoryO K L H (nPos H Δ) Y,
        (∀ ν, 0 < characterMultiplicity H Δ hY ν → Center.centralCharacter H Δ ν = χ) →
        HasGeneralizedCentralCharacter χ Y := by
      intro Y _ _ hY
      induction hY with
      | of_subsingleton =>
        intro _ _ _ hY hs z y
        exact ⟨0,Subsingleton.elim _ _⟩
      | @of_simple_quotient Y _ _ Q _ hQ ih =>
        intro _ _ _ hY hs
        have hadd (μ : H →ₗ[K] K) := congrArg (fun c => c μ)
          (characterMultiplicity_submodule_add_quotient H Δ hY Q)
        simp only [Finsupp.add_apply] at hadd
        have hsub := ih (hY.submodule Q) (fun ν hp => hs ν (by
          have := characterMultiplicity_nonneg H Δ (hY.quotient Q) ν
          have := hadd ν
          omega))
        obtain ⟨ν,⟨e⟩⟩ := (hY.quotient Q).exists_simpleQuotient_equiv H Δ
        have hm := (ProjectiveMultiplicity.characterMultiplicity_equiv H Δ (hY.quotient Q)
          (Verma.simpleQuotient_isInCategoryO H Δ ν) e).trans (characterMultiplicity_simple H Δ ν)
        have hp : 0 < characterMultiplicity H Δ hY ν := by
          have ha := hadd ν
          rw [hm,Finsupp.single_eq_same] at ha
          have := characterMultiplicity_nonneg H Δ (hY.submodule Q) ν
          omega
        have hq : HasGeneralizedCentralCharacter χ (Y ⧸ Q) := by
          rw [← hs ν hp]
          exact hasGeneralizedCentralCharacter_of_scalar _ (Center.central_smul_of_simpleQuotient_equiv H Δ ν e)
        exact HasGeneralizedCentralCharacter.of_exact χ Q.subtype Q.mkQ (LinearMap.exact_subtype_mkQ Q) hsub hq
    exact aux (hM.isFiniteLength H Δ) hM

variable (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)

/-- Restricted duality for a Cartan-fixing anti-involution preserves and reflects every block. -/
theorem dual_pure_iff (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (X : CategoryO.{u,u,u} K L H (nPos H Δ)) :
    HasGeneralizedCentralCharacter χ (CategoryODuality.obj H Δ τ hτ X).obj ↔
      HasGeneralizedCentralCharacter χ X.obj := by
  rw [generalized_iff_factors H Δ (CategoryODuality.obj H Δ τ hτ X).property,
    generalized_iff_factors H Δ X.property,CategoryODuality.characterMultiplicity_obj]

variable (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)

/-- Restricted duality as an actual contravariant functor on the central block. -/
def blockFunctor : (CentralCategory H Δ χ)ᵒᵖ ⥤ CentralCategory H Δ χ where
  obj X := ⟨(CategoryODuality.obj H Δ τ hτ ((centralCategoryToO H Δ χ).obj X.unop)).obj,
    (CategoryODuality.obj H Δ τ hτ ((centralCategoryToO H Δ χ).obj X.unop)).property,
    (dual_pure_iff H Δ τ hτ χ _).2 X.unop.property.2⟩
  map f := ObjectProperty.homMk ((CategoryODuality.functor H Δ τ hτ).map
    ((centralCategoryToO H Δ χ).op.map f)).hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The ambient bidual evaluation restricts to the block. -/
def blockBidual : 𝟭 (CentralCategory H Δ χ) ≅
    (blockFunctor H Δ τ hτ χ).rightOp ⋙ blockFunctor H Δ τ hτ χ :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _
    (CategoryODuality.evalEquiv H Δ τ hτ ((centralCategoryToO H Δ χ).obj X)).toModuleIso) (by
      intro X Y f
      apply (centralCategoryToO H Δ χ).map_injective
      exact (CategoryODuality.bidualIso H Δ τ hτ).hom.naturality ((centralCategoryToO H Δ χ).map f))

/-- The contravariant central-block duality is an equivalence. -/
def blockEquivalence (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h) (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) : (CentralCategory H Δ χ)ᵒᵖ ≌ CentralCategory H Δ χ :=
  CategoryTheory.Equivalence.mk (blockFunctor H Δ τ hτ χ) (blockFunctor H Δ τ hτ χ).rightOp
    (NatIso.ofComponents (fun X => ((blockBidual H Δ τ hτ χ).app X.unop).symm.op) (by
      intro X Y f
      apply Quiver.Hom.unop_inj
      exact ((blockBidual H Δ τ hτ χ).inv.naturality f.unop).symm))
    (blockBidual H Δ τ hτ χ).symm

/-- Dualizing then projecting is naturally isomorphic to projecting then dualizing within the block. -/
def projectDualIso : CategoryODuality.functor H Δ τ hτ ⋙ TranslationFunctors.projection H Δ χ ≅
    (TranslationFunctors.projection H Δ χ).op ⋙ blockFunctor H Δ τ hτ χ := by
  let a := (CategoryODuality.equivalence H Δ τ hτ).toAdjunction.comp
    (CentralProjectionHom.projectionLeft H Δ χ)
  let b := (CentralProjectionHom.projectionRight H Δ χ).op.comp
    (blockEquivalence H Δ τ hτ χ).toAdjunction
  exact a.leftAdjointUniq (b.ofNatIsoRight (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)))

end BGG.CentralDuality
