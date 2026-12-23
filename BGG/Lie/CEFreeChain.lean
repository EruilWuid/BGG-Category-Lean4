import BGG.Lie.CEFreeComplex
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! The actual free Chevalley--Eilenberg chain complex in enveloping modules. -/
noncomputable section
namespace BGG.CEAugmentation
open CategoryTheory
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [NeZero (2 : K)]
local notation "U" => UniversalEnvelopingAlgebra K L

/-- The free differential is linear over the enveloping algebra. -/
def freeBoundaryU (n : ℕ) :
    (U ⊗[K] (⋀[K]^(n+1) L)) →ₗ[U] (U ⊗[K] (⋀[K]^n L)) :=
  freeActionBoundary n + TensorProduct.AlgebraTensorModule.map LinearMap.id
    (freeComplexBracket (K := K) (L := L) n)

/-- The bundled differential restricts to the map used in the Cartan proof. -/
theorem freeBoundaryU_restrictScalars (n : ℕ) :
    (freeBoundaryU (K := K) (L := L) n).restrictScalars K = freeComplexD n := by
  apply TensorProduct.ext'
  intro u w
  simp only [freeBoundaryU, freeComplexD, LinearMap.restrictScalars_apply,
    LinearMap.add_apply, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
    TensorProduct.map_tmul]

theorem freeBoundaryU_squared (n : ℕ) :
    (freeBoundaryU (K := K) (L := L) n).comp (freeBoundaryU (n+1)) = 0 := by
  apply LinearMap.ext
  intro t
  have h := DFunLike.congr_fun (freeComplex_squared (K := K) (L := L) n) t
  simpa only [LinearMap.comp_apply, ← freeBoundaryU_restrictScalars,
    LinearMap.restrictScalars_apply, LinearMap.zero_apply] using h

/-- The free Chevalley--Eilenberg chain complex of the actual Lie algebra. -/
def freeChainComplex : ChainComplex (ModuleCat U) ℕ :=
  ChainComplex.of
    (fun n => ModuleCat.of U (U ⊗[K] (⋀[K]^n L)))
    (fun n => ModuleCat.ofHom (freeBoundaryU n))
    (fun n => ModuleCat.hom_ext (freeBoundaryU_squared n))

@[simp] theorem freeChainComplex_d (n : ℕ) :
    (freeChainComplex (K := K) (L := L)).d (n+1) n = ModuleCat.ofHom (freeBoundaryU n) := by
  simp [freeChainComplex, ChainComplex.of.d]

/-- Each chain module is free over the actual enveloping algebra. -/
theorem freeChain_moduleFree (n : ℕ) : Module.Free U (U ⊗[K] (⋀[K]^n L)) := by
  infer_instance

theorem freeComplex_commutes (n : ℕ) (x : L) (z : U ⊗[K] (⋀[K]^(n+1) L)) :
    freeComplexD n (freeCartanQ (n+1) x z) = freeCartanQ n x (freeComplexD n z) :=
  BGG.GradedCartan.boundary_action_commutes freeComplexD freeCartanE freeCartanQ
    freeCartanE_span (fun m a b t => DFunLike.congr_fun (freeCartanQ_reverse_commutator m a b) t)
    (fun m a b t => DFunLike.congr_fun (freeCartanQ_insert m a b) t)
    freeComplex_zero freeComplex_cartan n x z

end BGG.CEAugmentation
