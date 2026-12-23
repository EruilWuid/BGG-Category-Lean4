import BGG.CategoryO.RelativeBorelCEAugmentation
import BGG.CategoryO.RelativeBorelCEProjective
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-! The genuine projective resolution of the Borel weight line in the relative category. -/

noncomputable section

namespace BGG.RelativeBorelFreeCE

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular RelativeBorel CEAugmentation
open scoped ModuleCat.Algebra TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

local notation "W" => RelativeWeightModules.Category K (bPos H Δ) (cartan H Δ)
local notation "J" => RelativeWeightModules.inclusion K (bPos H Δ) (cartan H Δ)

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

/-- The relative weight-category chain complex with the actual free CE boundaries. -/
def complex : ChainComplex W ℕ :=
  ChainComplex.of (term H Δ μ) (boundary H Δ μ) (fun n => by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change freeBoundaryU (K := K) (L := nNeg H Δ) n (freeBoundaryU (n+1) z) = 0
    exact LinearMap.congr_fun (freeBoundaryU_squared n) z)

@[simp] theorem complex_X (n : ℕ) : (complex H Δ μ).X n = term H Δ μ n := rfl

@[simp] theorem complex_d (n : ℕ) : (complex H Δ μ).d (n+1) n = boundary H Δ μ n := by
  simp [complex,ChainComplex.of.d]

/-- Exactness in the relative category is detected on the unchanged underlying module maps. -/
theorem exact_of_function_exact (S : ShortComplex W)
    (hS : Function.Exact S.f.hom.hom S.g.hom.hom) : S.Exact := by
  apply (S.exact_map_iff_of_faithful (J)).mp
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
  exact hS

/-- The usual augmentation defines the map to the relative weight line in degree zero. -/
def augmentationChainMap : complex H Δ μ ⟶ (ChainComplex.single₀ W).obj (line H Δ μ) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨augmentation H Δ μ,by
    rw [complex_d]
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact (augmentation_exact H Δ μ).linearMap_comp_eq_zero⟩

@[simp] theorem augmentationChainMap_f_zero :
    (augmentationChainMap H Δ μ).f 0 = augmentation H Δ μ := by
  rw [augmentationChainMap,ChainComplex.toSingle₀Equiv_symm_apply_f_zero]

/-- Exactness of the free augmented CE complex gives its relative quasi-isomorphism. -/
theorem augmentation_quasiIso : QuasiIso (augmentationChainMap H Δ μ) where
  quasiIsoAt i := by
    cases i with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      constructor
      · apply exact_of_function_exact H Δ
        change Function.Exact ((complex H Δ μ).d 1 0).hom.hom ((augmentationChainMap H Δ μ).f 0).hom.hom
        rw [show (1 : ℕ) = 0+1 from rfl,complex_d,augmentationChainMap_f_zero]
        exact augmentation_exact H Δ μ
      · change Epi ((augmentationChainMap H Δ μ).f 0)
        rw [augmentationChainMap_f_zero]
        apply (J).epi_of_epi_map
        exact (ModuleCat.epi_iff_surjective _).mpr (augmentation_surjective H Δ μ)
    | succ i =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ (i+2) (i+1) i (by simp) (by simp)]
      apply exact_of_function_exact H Δ
      simpa [HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',complex_d,complex_X]
        using boundary_exact H Δ μ i

/-- The relative CE complex is a projective resolution of the actual Borel weight line. -/
def projectiveResolution : ProjectiveResolution (line H Δ μ) where
  complex := complex H Δ μ
  projective n := projective_term H Δ μ n
  π := augmentationChainMap H Δ μ
  quasiIso := augmentation_quasiIso H Δ μ

end BGG.RelativeBorelFreeCE