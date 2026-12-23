import BGG.CategoryO.ProjectiveFlags
import BGG.CategoryO.ProjectiveClassification

noncomputable section
namespace BGG.ProjectiveClassification
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
set_option allowUnsafeReducibility true
attribute [local reducible] NativeVermaExtensions.simpleObj
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local instance coverFlags_simpleObj_simple (μ : H →ₗ[K] K) :
    IsSimpleModule (UniversalEnvelopingAlgebra K L) (NativeVermaExtensions.simpleObj H Δ μ).obj :=
  Verma.simpleQuotient_isSimple H Δ μ

theorem P_has_vermaFiltration (μ : H →ₗ[K] K) :
    Nonempty (VermaFiltration (M:=(P H Δ μ).obj) H Δ) := by
  letI := P_projective H Δ μ
  exact CategoryO.projective_has_vermaFiltration H Δ (P H Δ μ)

theorem P_unique_maximal (μ : H →ₗ[K] K) :
    ∃! T : Submodule (UniversalEnvelopingAlgebra K L) (P H Δ μ).obj, IsCoatom T :=
  (simpleCover H Δ μ).unique_maximal H Δ

/-- The canonical simple-head quotient of a native Verma object. -/
def vermaHead (μ : H →ₗ[K] K) :
    CategoryO.vermaObject H Δ μ ⟶ NativeVermaExtensions.simpleObj H Δ μ :=
  ObjectProperty.homMk (ModuleCat.ofHom (Verma.maximalSubmodule H Δ μ).mkQ)

/-- The projective cover of the simple head surjects onto its Verma module. -/
theorem P_surjects_verma (μ : H →ₗ[K] K) :
    ∃ f : P H Δ μ ⟶ CategoryO.vermaObject H Δ μ,
      Function.Surjective f.hom ∧ f ≫ vermaHead H Δ μ = (simpleCover H Δ μ).q := by
  letI := P_projective H Δ μ
  have : Epi (vermaHead H Δ μ) :=
    (categoryO_epi_iff_surjective H (nPos H Δ) _).mpr
      (Verma.maximalSubmodule H Δ μ).mkQ_surjective
  letI := (simpleCover H Δ μ).projective
  obtain ⟨f,hf⟩ := Projective.factors (simpleCover H Δ μ).q (vermaHead H Δ μ)
  refine ⟨f, ?_, hf⟩
  apply LinearMap.range_eq_top.mp
  by_contra hn
  have hr := Verma.proper_le_maximalSubmodule H Δ μ f.hom.hom.range hn
  obtain ⟨p,hp⟩ := (simpleCover H Δ μ).surjective (Verma.simpleGenerator H Δ μ)
  have hz : (vermaHead H Δ μ).hom.hom (f.hom.hom p) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (hr (LinearMap.mem_range_self _ _))
  have he := congrArg (fun t : P H Δ μ ⟶ NativeVermaExtensions.simpleObj H Δ μ => t.hom.hom p) hf
  change (vermaHead H Δ μ).hom.hom (f.hom.hom p) = (simpleCover H Δ μ).q.hom.hom p at he
  rw [hz, hp] at he
  exact Verma.simpleGenerator_ne_zero H Δ μ he.symm
end BGG.ProjectiveClassification


