import BGG.CategoryO.ProjectiveClassification
import BGG.CategoryO.HomFiniteCategory
import BGG.CategoryO.ProjectiveHomBound

/-! Hom spaces from the actual projective cover to simple highest-weight objects. -/
noncomputable section
namespace BGG.ProjectiveHom
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
set_option allowUnsafeReducibility true
attribute [local reducible] NativeVermaExtensions.simpleObj
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local instance : DecidableEq (H →ₗ[K] K) := Classical.decEq _
local instance simpleObj_simple (μ : H →ₗ[K] K) :
    IsSimpleModule (UniversalEnvelopingAlgebra K L) (NativeVermaExtensions.simpleObj H Δ μ).obj :=
  Verma.simpleQuotient_isSimple H Δ μ

/-- A nonzero map from a projective cover to a simple object identifies its simple head. -/
theorem eq_of_P_hom_simple_ne_zero (μ ν : H →ₗ[K] K)
    (f : ProjectiveClassification.P H Δ μ ⟶ NativeVermaExtensions.simpleObj H Δ ν)
    (hf : f ≠ 0) : μ = ν := by
  let C := ProjectiveClassification.simpleCover H Δ μ
  have hf' : f.hom.hom ≠ 0 := by
    intro hz
    apply hf
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact hz
  have hsurj := LinearMap.surjective_of_ne_zero hf'
  let e := f.hom.hom.quotKerEquivOfSurjective hsurj
  have hk : IsCoatom f.hom.hom.ker := isSimpleModule_iff_isCoatom.mp (IsSimpleModule.congr e)
  obtain ⟨T,hT,huniq⟩ := C.unique_maximal H Δ
  have heq : f.hom.hom.ker = C.q.hom.hom.ker :=
    (huniq _ hk).trans (huniq _ (C.kernel_isCoatom H Δ)).symm
  let d := C.q.hom.hom.quotKerEquivOfSurjective C.surjective
  have hiso : Nonempty (Verma.SimpleQuotient H Δ μ ≃ₗ[UniversalEnvelopingAlgebra K L]
      Verma.SimpleQuotient H Δ ν) := by
    dsimp only [e] at e
    rw [heq] at e
    exact ⟨d.symm.trans e⟩
  exact (Verma.simpleQuotient_equiv_iff H Δ μ ν).mp hiso

/-- Projective-cover Hom to a different simple highest-weight module vanishes. -/
theorem P_hom_simple_eq_zero_of_ne (μ ν : H →ₗ[K] K) (hne : μ ≠ ν)
    (f : ProjectiveClassification.P H Δ μ ⟶ NativeVermaExtensions.simpleObj H Δ ν) : f = 0 := by
  by_contra hf
  exact hne (eq_of_P_hom_simple_ne_zero H Δ μ ν f hf)


/-- The chosen cover has a nonzero map to its simple head. -/
theorem cover_map_ne_zero (μ : H →ₗ[K] K) :
    (ProjectiveClassification.simpleCover H Δ μ).q ≠ 0 := by
  intro hz
  let C := ProjectiveClassification.simpleCover H Δ μ
  obtain ⟨p,hp⟩ := C.surjective (Verma.simpleGenerator H Δ μ)
  apply Verma.simpleGenerator_ne_zero H Δ μ
  have hh := congrArg (fun f : C.P ⟶ NativeVermaExtensions.simpleObj H Δ μ => f.hom.hom p) hz
  exact hp.symm.trans hh

/-- The Hom space from the actual projective cover to its own simple head is one-dimensional. -/
theorem finrank_P_hom_simple_self (μ : H →ₗ[K] K) :
    Module.finrank K (ProjectiveClassification.P H Δ μ ⟶ NativeVermaExtensions.simpleObj H Δ μ) = 1 := by
  letI := categoryO_hom_finite H Δ (ProjectiveClassification.P H Δ μ) (NativeVermaExtensions.simpleObj H Δ μ)
  letI : Nontrivial (ProjectiveClassification.P H Δ μ ⟶ NativeVermaExtensions.simpleObj H Δ μ) :=
    ⟨⟨(ProjectiveClassification.simpleCover H Δ μ).q,0,cover_map_ne_zero H Δ μ⟩⟩
  apply le_antisymm
  · have hle := ProjectiveClassification.finrank_P_hom_le_weightSpace H Δ μ
      (NativeVermaExtensions.simpleObj H Δ μ)
    have hd := Verma.simple_character_highest H Δ μ
    exact hle.trans_eq hd
  · exact Module.finrank_pos

/-- Humphreys 3.10(i) on simple objects: projective covers detect their own simple head. -/
theorem finrank_P_hom_simple (μ ν : H →ₗ[K] K) :
    Module.finrank K (ProjectiveClassification.P H Δ μ ⟶ NativeVermaExtensions.simpleObj H Δ ν) =
      if μ = ν then 1 else 0 := by
  classical
  by_cases he : μ = ν
  · subst ν
    simpa only [ite_true] using finrank_P_hom_simple_self H Δ μ
  · rw [if_neg he]
    letI : Subsingleton (ProjectiveClassification.P H Δ μ ⟶ NativeVermaExtensions.simpleObj H Δ ν) :=
      ⟨fun f g => (P_hom_simple_eq_zero_of_ne H Δ μ ν he f).trans
        (P_hom_simple_eq_zero_of_ne H Δ μ ν he g).symm⟩
    exact Module.finrank_zero_of_subsingleton

end BGG.ProjectiveHom

