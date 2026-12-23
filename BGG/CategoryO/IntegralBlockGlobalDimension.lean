import BGG.CategoryO.BGGGlobalDimension
import BGG.CategoryO.RegularBlockDimension
import BGG.CategoryO.CentralProjectionHom
import BGG.CategoryO.CentralProjective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction

/-! The ambient projective dimension agrees with its intrinsic block value. -/
noncomputable section
namespace BGG.IntegralBlockGlobalDimension
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits LieAlgebra.IsKilling
open BGG.CategoryO BGG.Lie.RootTriangular TranslationFunctors
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
attribute [local instance] VermaHigherExtBounds.linkage_enoughProjectives VermaHigherExtBounds.linkage_hasExt
set_option maxHeartbeats 2800000

private def projectPureIso (χ : Subalgebra.center K U →ₐ[K] K) (Y : CentralCategory H Δ χ) :
    (projection H Δ χ).obj ((centralCategoryToO H Δ χ).obj Y) ≅ Y := by
  have htop : Center.centralCharacterSpace (M := Y.obj) χ = ⊤ :=
    Submodule.eq_top_iff'.mpr (CentralProjectionHom.mem_component H Δ χ Y)
  exact ObjectProperty.isoMk _ (LinearEquiv.ofTop _ htop).toModuleIso

/-- A projective dimension bound on a block object is equivalent to the same bound after inclusion. -/
theorem dimensionLT_iff (χ : Subalgebra.center K U →ₐ[K] K) (X : CentralCategory H Δ χ) (n : ℕ) :
    HasProjectiveDimensionLT X n ↔ HasProjectiveDimensionLT ((centralCategoryToO H Δ χ).obj X) n := by
  let I := centralCategoryToO H Δ χ
  let P := projection H Δ χ
  let a : I ⊣ P := CentralProjectionHom.projectionRight H Δ χ
  let b : P ⊣ I := CentralProjectionHom.projectionLeft H Δ χ
  letI : I.IsLeftAdjoint := a.isLeftAdjoint
  letI : I.IsRightAdjoint := b.isRightAdjoint
  letI : P.IsLeftAdjoint := b.isLeftAdjoint
  letI : P.IsRightAdjoint := a.isRightAdjoint
  letI : I.Additive := { map_add := rfl }
  letI : P.Additive := { map_add := rfl }
  letI : HasExt.{u} (CentralCategory H Δ χ) := hasExt_of_enoughProjectives.{u} _
  constructor
  · intro h
    letI := h
    apply HasProjectiveDimensionLT.mk
    intro i hi Y e
    let e' := a.extEquiv (X := X) (Y := Y) (n := i)
    apply e'.injective
    rw [map_zero]
    exact (e' e).eq_zero_of_hasProjectiveDimensionLT n hi
  · intro h
    letI := h
    apply HasProjectiveDimensionLT.mk
    intro i hi Y e
    let e' := a.extEquiv (X := X) (Y := I.obj Y) (n := i)
    letI : Subsingleton (Ext (I.obj X) (I.obj Y) i) :=
      HasProjectiveDimensionLT.subsingleton (I.obj X) n i hi (I.obj Y)
    letI : Subsingleton (Ext X (P.obj (I.obj Y)) i) := e'.symm.injective.subsingleton
    letI : Subsingleton (Ext X Y i) :=
      StandardFiltration.target_ext_subsingleton_of_iso X (projectPureIso H Δ χ Y) i
    exact Subsingleton.elim _ _

/-- Projective dimension computed intrinsically in the block agrees with its ambient value. -/
theorem projectiveDimension_eq (χ : Subalgebra.center K U →ₐ[K] K) (X : CentralCategory H Δ χ) :
    projectiveDimension X = projectiveDimension ((centralCategoryToO H Δ χ).obj X) := by
  unfold projectiveDimension
  congr 1
  ext d
  exact ⟨fun h i hi => (dimensionLT_iff H Δ χ X i).mp (h i hi),
    fun h i hi => (dimensionLT_iff H Δ χ X i).mpr (h i hi)⟩

/-- The actual regular integral central block has global dimension twice the longest Weyl length. -/
theorem globalDimension_eq (lam : H →ₗ[K] K) (hl : DominantIntegral H Δ lam) :
    (⨆ X : CentralCategory H Δ (Center.centralCharacter H Δ lam), projectiveDimension X) =
      (2 * Weight.weylLength H Δ (RootWords.longest (rootSystem H) Δ) : ℕ) := by
  let χ := Center.centralCharacter H Δ lam
  apply le_antisymm
  · apply iSup_le
    intro X
    rw [projectiveDimension_eq H Δ χ X]
    exact RegularBlockDimension.central_block_projectiveDimension_le H Δ lam hl
      ((centralCategoryToO H Δ χ).obj X) X.property.2
  · let S := centralSimple H Δ χ lam rfl
    have h : projectiveDimension S =
        (2 * Weight.weylLength H Δ (RootWords.longest (rootSystem H) Δ) : ℕ) := by
      rw [projectiveDimension_eq H Δ χ S, Weight.weylLength_eq_rootWords_length]
      exact BGGGlobalDimension.dominant_projectiveDimension H Δ lam hl
    rw [← h]
    exact le_iSup (fun X : CentralCategory H Δ χ => projectiveDimension X) S

end BGG.IntegralBlockGlobalDimension
