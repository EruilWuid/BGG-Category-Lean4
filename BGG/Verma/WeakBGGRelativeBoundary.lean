import BGG.Verma.WeakBGGRelativeProjection
import BGG.Verma.TensorIdentityUniversal
import BGG.Lie.CEFreeChain
import BGG.Lie.AlternatingSplitQuotient

noncomputable section
namespace BGG.Verma.WeakBGGRelativeBoundary
open BGG.Lie.RootTriangular Module LieAlgebra.IsKilling BGG.CEAugmentation WeakBGGRelativeProjection
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] WeakBGGTerms.borelModule WeakBGGTerms.borelTower
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L

def sectionMap : BGG.Lie.BorelQuotient.Space H Δ →ₗ[K] L :=
  (nNeg H Δ).toSubmodule.subtype.comp (BGG.Lie.BorelQuotient.negativeEquiv H Δ).symm.toLinearMap

theorem quotient_section : (BGG.Lie.BorelQuotient.quotientMap H Δ).comp (sectionMap H Δ) = LinearMap.id := by
  ext x
  exact (BGG.Lie.BorelQuotient.negativeEquiv H Δ).apply_symm_apply x

def projectedD (n : ℕ) := (projection H Δ n).comp (freeBoundaryU (K := K) (L := L) n)

theorem projectedD_apply (n : ℕ) (z : U ⊗[K] (⋀[K]^(n+1) L)) :
    projectedD H Δ n z = projection H Δ n (freeComplexD n z) := by
  exact congrArg (projection H Δ n) (DFunLike.congr_fun (freeBoundaryU_restrictScalars n) z)

theorem projectedD_E (n : ℕ) (b : bPos H Δ) (z : U ⊗[K] (⋀[K]^n L)) :
    projectedD H Δ n (freeCartanE n (b : L) z) = 0 := by
  rw [projectedD_apply]
  cases n with
  | zero => rw [freeComplex_zero]; exact DFunLike.congr_fun (projection_Q H Δ 0 b) z
  | succ n =>
    rw [freeComplex_cartan, map_sub, show projection H Δ (n+1) (freeCartanQ (n+1) (b : L) z) = 0
      from DFunLike.congr_fun (projection_Q H Δ (n+1) b) z,
      show projection H Δ (n+1) (freeCartanE n (b : L) (freeComplexD n z)) = 0
      from DFunLike.congr_fun (projection_E H Δ n b) _, sub_zero]

def onWedge (n : ℕ) : (⋀[K]^(n+1) L) →ₗ[K] WeakBGGTerms.Term H Δ n :=
  ((projectedD H Δ n).restrictScalars K).comp (TensorProduct.mk K U _ 1)

def onFiber (n : ℕ) : WeakBGGTerms.Fiber H Δ (n+1) →ₗ[K] WeakBGGTerms.Term H Δ n :=
  (onWedge H Δ n).comp (exteriorPower.map (n+1) (sectionMap H Δ))

theorem onFiber_quotient (n : ℕ) (w : ⋀[K]^(n+1) L) :
    onFiber H Δ n (exteriorQuotient H Δ (n+1) w) = onWedge H Δ n w := by
  let a := (onWedge H Δ n).compAlternatingMap (exteriorPower.ιMulti K (n+1))
  have hk (v : Fin (n+1) → L) (i : Fin (n+1)) (hi : v i ∈ (BGG.Lie.BorelQuotient.quotientMap H Δ).ker) :
      a v = 0 := by
    apply AlternatingSplitQuotient.kernel_slot_of_first _ a _ v i hi
    intro t ht
    let b : bPos H Δ := ⟨t 0, (Submodule.Quotient.mk_eq_zero _).mp ht⟩
    have he := projectedD_E H Δ n b ((1 : U) ⊗ₜ[K] exteriorPower.ιMulti K n (Fin.tail t))
    rw [freeCartanE_tmul] at he
    simpa [a, onWedge, wedgePrepend, b, Matrix.vecCons, Fin.cons_self_tail] using he
  have hh : (onFiber H Δ n).comp (exteriorQuotient H Δ (n+1)) = onWedge H Δ n := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    have h := AlternatingSplitQuotient.descend_apply _ _ (quotient_section H Δ) a hk v
    simpa [a, onFiber, exteriorQuotient, AlternatingMap.compLinearMap_apply, Function.comp_def] using h
  exact DFunLike.congr_fun hh w

theorem projectedD_tmul (n : ℕ) (u : U) (w : ⋀[K]^(n+1) L) :
    projectedD H Δ n (u ⊗ₜ[K] w) = u • onWedge H Δ n w := by
  change _ = u • projectedD H Δ n ((1 : U) ⊗ₜ[K] w)
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem onFiber_lie (n : ℕ) (b : bPos H Δ) (v : WeakBGGTerms.Fiber H Δ (n+1)) :
    onFiber H Δ n ⁅b,v⁆ = UniversalEnvelopingAlgebra.ι K (b : L) • onFiber H Δ n v := by
  obtain ⟨w, hw⟩ := exteriorPower.map_surjective (n := n+1) ((bPos H Δ).toSubmodule.mkQ_surjective) v
  change exteriorQuotient H Δ (n+1) w = v at hw
  rw [← hw, ← exteriorQuotient_lie, onFiber_quotient, onFiber_quotient]
  have hq : projectedD H Δ n (freeCartanQ (n+1) (b : L) ((1 : U) ⊗ₜ[K] w)) = 0 := by
    rw [projectedD_apply, freeComplex_commutes]
    exact DFunLike.congr_fun (projection_Q H Δ n b) _
  rw [freeCartanQ_tmul, map_sub, one_mul, projectedD_tmul, projectedD_tmul, one_smul] at hq
  exact (sub_eq_zero.mp hq).symm

def differential (n : ℕ) : WeakBGGTerms.Term H Δ (n+1) →ₗ[U] WeakBGGTerms.Term H Δ n :=
  Induction.universal _ (onFiber H Δ n) (Induction.equivariant_of_iota _ _ (by
    intro b v
    change onFiber H Δ n ((envelopingModule (LieModule.toEnd K (bPos H Δ)
      (WeakBGGTerms.Fiber H Δ (n+1)))).smul _ v) = _
    rw [envelopingModule_ι_smul]
    exact onFiber_lie H Δ n b v))

theorem intertwines (n : ℕ) (z : U ⊗[K] (⋀[K]^(n+1) L)) :
    differential H Δ n (projection H Δ (n+1) z) = projectedD H Δ n z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u w =>
    rw [projection_tmul, differential, Induction.universal_tensor, onFiber_quotient, projectedD_tmul]
  | add u v hu hv => simp only [map_add, hu, hv]

theorem squared (n : ℕ) : (differential H Δ n).comp (differential H Δ (n+1)) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := projection_surjective H Δ (n+2) x
  change differential H Δ n (differential H Δ (n+1) (projection H Δ (n+2) z)) = 0
  rw [intertwines]
  change differential H Δ n (projection H Δ (n+1) (freeBoundaryU (n+1) z)) = 0
  rw [intertwines]
  change projection H Δ n (freeBoundaryU n (freeBoundaryU (n+1) z)) = 0
  rw [show freeBoundaryU n (freeBoundaryU (n+1) z) = 0 from DFunLike.congr_fun (freeBoundaryU_squared n) z, map_zero]

end BGG.Verma.WeakBGGRelativeBoundary
