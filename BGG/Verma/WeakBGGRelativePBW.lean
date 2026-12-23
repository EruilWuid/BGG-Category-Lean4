import BGG.Verma.WeakBGGRelativeBoundary
import BGG.Verma.WeakBGGTermPBW
import BGG.Lie.CEFreeNaturality
import Mathlib.Algebra.Exact.Basic

noncomputable section
namespace BGG.Verma.WeakBGGRelativePBW
open BGG.Lie.RootTriangular LieAlgebra.IsKilling BGG.CEAugmentation
open WeakBGGTermPBW WeakBGGRelativeProjection WeakBGGRelativeBoundary
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] WeakBGGTerms.borelModule WeakBGGTerms.borelTower
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "N" => nNeg H Δ
local notation "UN" => UniversalEnvelopingAlgebra K N

/-- The PBW comparison is inclusion of the negative chains followed by projection. -/
theorem projection_inclusion (n : ℕ) :
    ((projection H Δ n).restrictScalars K).comp (freeChainMap (nNeg H Δ).incl n) =
      (termEquiv H Δ n).toLinearMap := by
  apply TensorProduct.ext'
  intro u z
  let t := TensorProduct.mk K UN (⋀[K]^n N) u
  have h : (((projection H Δ n).restrictScalars K).comp (freeChainMap (nNeg H Δ).incl n)).comp t =
      (termEquiv H Δ n).toLinearMap.comp t := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change projection H Δ n (freeChainMap (nNeg H Δ).incl n (u ⊗ₜ[K] exteriorPower.ιMulti K n v)) =
      termEquiv H Δ n (u ⊗ₜ[K] exteriorPower.ιMulti K n v)
    rw [freeChainMap_tmul, projection_tmul, exteriorPower.map_apply_ιMulti,
      termEquiv_tmul_wedge]
    simp only [exteriorQuotient, exteriorPower.map_apply_ιMulti] <;> rfl
  exact DFunLike.congr_fun h z

/-- The actual relative boundary corresponds to the negative free boundary. -/
theorem differential_comparison (n : ℕ) :
    ((differential H Δ n).restrictScalars K).comp (termEquiv H Δ (n+1)).toLinearMap =
      (termEquiv H Δ n).toLinearMap.comp ((freeBoundaryU (K := K) (L := N) n).restrictScalars K) := by
  apply LinearMap.ext
  intro z
  let j := (nNeg H Δ).incl
  have hp (m : ℕ) (t : UN ⊗[K] (⋀[K]^m N)) :
      projection H Δ m (freeChainMap j m t) = termEquiv H Δ m t :=
    DFunLike.congr_fun (projection_inclusion H Δ m) t
  have hD : freeBoundaryU n z = freeComplexD n z :=
    DFunLike.congr_fun (freeBoundaryU_restrictScalars (K := K) (L := N) n) z
  change differential H Δ n (termEquiv H Δ (n+1) z) = termEquiv H Δ n (freeBoundaryU n z)
  rw [← hp (n+1) z, intertwines, projectedD_apply, hD, ← hp n (freeComplexD n z)]
  exact congrArg (projection H Δ n) (DFunLike.congr_fun (freeChainMap_boundary j n) z).symm

/-- Exactness at every positive relative term is equivalent to exactness of the
negative free complex at the same degree. -/
theorem exact_iff_negative (n : ℕ) :
    Function.Exact (differential H Δ (n+1)) (differential H Δ n) ↔
      Function.Exact (freeBoundaryU (K := K) (L := N) (n+1)) (freeBoundaryU n) := by
  exact Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := termEquiv H Δ (n+2)) (e₂ := termEquiv H Δ (n+1)) (e₃ := termEquiv H Δ n)
    (differential_comparison H Δ (n+1)) (differential_comparison H Δ n)

end BGG.Verma.WeakBGGRelativePBW
