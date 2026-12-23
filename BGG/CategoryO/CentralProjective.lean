import BGG.CategoryO.CentralCategory
import BGG.CategoryO.ProjectiveCentralBlock
import BGG.CategoryO.HomFiniteCategory

/-! Actual projective covers and finite Hom in the central-character category. -/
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

/-- Epimorphisms in the central-character category are actual module surjections. -/
theorem centralCategory_epi_iff_surjective {X Y : CentralCategory H Δ χ} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f.hom := by
  constructor
  · intro h
    have hm : Epi ((centralCategoryInclusion H Δ χ).map f) := inferInstance
    exact (ModuleCat.epi_iff_surjective _).mp hm
  · intro h
    have hm : Epi ((centralCategoryInclusion H Δ χ).map f) :=
      (ModuleCat.epi_iff_surjective _).mpr h
    exact (centralCategoryInclusion H Δ χ).epi_of_epi_map hm

/-- Monomorphisms in the central-character category are actual module injections. -/
theorem centralCategory_mono_iff_injective {X Y : CentralCategory H Δ χ} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f.hom := by
  constructor
  · intro h
    have hm : Mono ((centralCategoryInclusion H Δ χ).map f) := inferInstance
    exact (ModuleCat.mono_iff_injective _).mp hm
  · intro h
    have hm : Mono ((centralCategoryInclusion H Δ χ).map f) :=
      (ModuleCat.mono_iff_injective _).mpr h
    exact (centralCategoryInclusion H Δ χ).mono_of_mono_map hm

/-- Every actual Hom space inside the central-character category is finite-dimensional. -/
theorem centralCategory_hom_finite (M N : CentralCategory H Δ χ) :
    Module.Finite K (M ⟶ N) := by
  letI := categoryOProperty_hom_finite H Δ M.obj N.obj M.property.1 N.property.1
  exact Module.Finite.of_injective
    (InducedCategory.homLinearEquiv (R:=K) (X:=M) (Y:=N)).toLinearMap
    (InducedCategory.homLinearEquiv (R:=K) (X:=M) (Y:=N)).injective

/-- A whole-category projective remains projective when its object belongs to this block. -/
theorem centralCategory_projective_of_projective (P : CentralCategory H Δ χ)
    (hP : Projective ((centralCategoryToO H Δ χ).obj P)) : Projective P := by
  letI := hP
  constructor
  intro E X f e he
  let fO := (centralCategoryToO H Δ χ).map f
  let eO := (centralCategoryToO H Δ χ).map e
  letI : Epi eO := (categoryO_epi_iff_surjective H (nPos H Δ) eO).mpr
    ((centralCategory_epi_iff_surjective H Δ χ e).mp he)
  obtain ⟨a,ha⟩ := Projective.factors fO eO
  refine ⟨ObjectProperty.homMk a.hom, ?_⟩
  apply ObjectProperty.hom_ext
  exact congrArg (fun g => g.hom) ha

variable [IsAlgClosed K]
set_option allowUnsafeReducibility true
attribute [local reducible] ProjectiveClassification.P NativeVermaExtensions.simpleObj

/-- Essentiality forces the whole-category cover of a block object into the same block. -/
theorem cover_hasGeneralizedCentralCharacter (M : CentralCategory H Δ χ) :
    HasGeneralizedCentralCharacter χ
      (ProjectiveClassification.cover H Δ ((centralCategoryToO H Δ χ).obj M)).P.obj := by
  let C := ProjectiveClassification.cover H Δ ((centralCategoryToO H Δ χ).obj M)
  apply (hasGeneralizedCentralCharacter_iff_space_eq_top (M:=C.P.obj) χ).mpr
  apply C.essential (Center.centralCharacterSpace (M:=C.P.obj) χ)
  intro y
  have hy : y ∈ Center.centralCharacterSpace (M:=M.obj) χ := by
    apply (mem_centralCharacterSpace_iff_smul M.obj χ y).mpr
    exact fun z => M.property.2 z y
  obtain ⟨x,hx,hxy⟩ := exists_centralCharacter_preimage H Δ C.P.property
    C.q.hom.hom C.surjective χ hy
  exact ⟨⟨x,hx⟩,hxy⟩

/-- An actual projective object over each object of the central-character category. -/
def centralProjectiveOver (M : CentralCategory H Δ χ) : CentralCategory H Δ χ :=
  ⟨(ProjectiveClassification.cover H Δ ((centralCategoryToO H Δ χ).obj M)).P.obj,
    (ProjectiveClassification.cover H Δ ((centralCategoryToO H Δ χ).obj M)).P.property,
    cover_hasGeneralizedCentralCharacter H Δ χ M⟩

instance centralProjectiveOver_projective (M : CentralCategory H Δ χ) :
    Projective (centralProjectiveOver H Δ χ M) := by
  apply centralCategory_projective_of_projective H Δ χ
  exact (ProjectiveClassification.cover H Δ ((centralCategoryToO H Δ χ).obj M)).projective

/-- The actual essential-cover epimorphism onto each central-character object. -/
def centralProjectiveπ (M : CentralCategory H Δ χ) : centralProjectiveOver H Δ χ M ⟶ M :=
  ObjectProperty.homMk
    (ProjectiveClassification.cover H Δ ((centralCategoryToO H Δ χ).obj M)).q.hom

theorem centralProjectiveπ_surjective (M : CentralCategory H Δ χ) :
    Function.Surjective (centralProjectiveπ H Δ χ M).hom :=
  (ProjectiveClassification.cover H Δ ((centralCategoryToO H Δ χ).obj M)).surjective

instance centralProjectiveπ_epi (M : CentralCategory H Δ χ) :
    Epi (centralProjectiveπ H Δ χ M) :=
  (centralCategory_epi_iff_surjective H Δ χ _).mpr
    (centralProjectiveπ_surjective H Δ χ M)

/-- Enough projectives is proved for the actual central-character category. -/
instance centralCategory_enoughProjectives : EnoughProjectives (CentralCategory H Δ χ) where
  presentation M := ⟨⟨centralProjectiveOver H Δ χ M, centralProjectiveπ H Δ χ M⟩⟩

/-- The actual projective cover, bundled in any equal central-character category. -/
def centralProjective (μ : H →ₗ[K] K) (hμ : Center.centralCharacter H Δ μ = χ) :
    CentralCategory H Δ χ :=
  ⟨(ProjectiveClassification.P H Δ μ).obj,
    hμ ▸ ProjectiveClassification.P_centralBlockProperty H Δ μ⟩

/-- The actual simple quotient, bundled in any equal central-character category. -/
def centralSimple (μ : H →ₗ[K] K) (hμ : Center.centralCharacter H Δ μ = χ) :
    CentralCategory H Δ χ :=
  ⟨(NativeVermaExtensions.simpleObj H Δ μ).obj,
    hμ ▸ simple_centralBlockProperty H Δ μ⟩

/-- Projectivity here is proved from whole O and the actual full inclusion. -/
instance centralProjective_projective (μ : H →ₗ[K] K)
    (hμ : Center.centralCharacter H Δ μ = χ) :
    Projective (centralProjective H Δ χ μ hμ) := by
  apply centralCategory_projective_of_projective H Δ χ
  exact ProjectiveClassification.P_projective H Δ μ

/-- The original essential-cover map in the actual central-character category. -/
def centralCoverMap (μ : H →ₗ[K] K) (hμ : Center.centralCharacter H Δ μ = χ) :
    centralProjective H Δ χ μ hμ ⟶ centralSimple H Δ χ μ hμ :=
  ObjectProperty.homMk (ProjectiveClassification.simpleCover H Δ μ).q.hom

theorem centralCoverMap_surjective (μ : H →ₗ[K] K)
    (hμ : Center.centralCharacter H Δ μ = χ) :
    Function.Surjective (centralCoverMap H Δ χ μ hμ).hom :=
  (ProjectiveClassification.simpleCover H Δ μ).surjective

instance centralCoverMap_epi (μ : H →ₗ[K] K)
    (hμ : Center.centralCharacter H Δ μ = χ) :
    Epi (centralCoverMap H Δ χ μ hμ) :=
  (centralCategory_epi_iff_surjective H Δ χ _).mpr
    (centralCoverMap_surjective H Δ χ μ hμ)

/-- The map remains essential on the actual enveloping-module sublattice. -/
theorem centralCoverMap_essential (μ : H →ₗ[K] K)
    (hμ : Center.centralCharacter H Δ μ = χ)
    (T : Submodule (UniversalEnvelopingAlgebra K L) (centralProjective H Δ χ μ hμ).obj)
    (hT : Function.Surjective ((centralCoverMap H Δ χ μ hμ).hom.hom.comp T.subtype)) :
    T = ⊤ :=
  (ProjectiveClassification.simpleCover H Δ μ).essential T hT

end BGG.CategoryO
