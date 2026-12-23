import BGG.CategoryO.ProjectiveClassification
import BGG.CategoryO.ProjectiveGlobal

/-! The actual projective cover in all of O belongs to its head's central block. -/
noncomputable section
namespace BGG.ProjectiveClassification
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
set_option allowUnsafeReducibility true
attribute [local reducible] NativeVermaExtensions.simpleObj P
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The head's generalized central-character component exhausts its actual projective cover.
The cover is chosen in all of O; its essentiality forces this component to be the whole module. -/
theorem P_centralCharacterSpace_eq_top (μ : H →ₗ[K] K) :
    Center.centralCharacterSpace (M:=(P H Δ μ).obj) (Center.centralCharacter H Δ μ) = ⊤ := by
  let C := simpleCover H Δ μ
  let χ := Center.centralCharacter H Δ μ
  let S := Center.centralCharacterSpace (M:=C.P.obj) χ
  change S = ⊤
  apply C.essential S
  intro y
  have hy : y ∈ Center.centralCharacterSpace (M:=(NativeVermaExtensions.simpleObj H Δ μ).obj) χ := by
    apply (CategoryO.mem_centralCharacterSpace_iff_smul
      (NativeVermaExtensions.simpleObj H Δ μ).obj χ y).mpr
    exact fun z => (CategoryO.simple_centralBlockProperty H Δ μ).2 z y
  obtain ⟨x,hx,hxy⟩ := CategoryO.exists_centralCharacter_preimage H Δ C.P.property
    C.q.hom.hom C.surjective χ hy
  exact ⟨⟨x,hx⟩,hxy⟩

/-- The actual full-category projective cover has the generalized central character of its head. -/
theorem P_hasGeneralizedCentralCharacter (μ : H →ₗ[K] K) :
    CategoryO.HasGeneralizedCentralCharacter (Center.centralCharacter H Δ μ) (P H Δ μ).obj := by
  apply (CategoryO.hasGeneralizedCentralCharacter_iff_space_eq_top
    (M:=(P H Δ μ).obj) (Center.centralCharacter H Δ μ)).mpr
  exact P_centralCharacterSpace_eq_top H Δ μ

/-- Membership in the actual full central-character subcategory, without a block assumption. -/
theorem P_centralBlockProperty (μ : H →ₗ[K] K) :
    CategoryO.centralBlockProperty H Δ (Center.centralCharacter H Δ μ) (P H Δ μ).obj :=
  ⟨(P H Δ μ).property, P_hasGeneralizedCentralCharacter H Δ μ⟩

end BGG.ProjectiveClassification

