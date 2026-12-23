import BGG.Lie.CEFreeBracketInsertion

noncomputable section
namespace BGG.CEAugmentation
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ι" => (UniversalEnvelopingAlgebra.ι K : L →ₗ⁅K⁆ U)
local notation "W" n => (⋀[K]^n L)

private theorem wedgePrepend_generator (n : ℕ) (y : L) (v : Fin n → L) :
    wedgePrepend n y (exteriorPower.ιMulti K n v) =
      exteriorPower.ιMulti K (n+1) (Matrix.vecCons y v) := by simp [wedgePrepend]

theorem exterior_ad_prepend (n : ℕ) (x y : L) (z : W n) :
    ⁅x, wedgePrepend n y z⁆ = wedgePrepend n ⁅x,y⁆ z + wedgePrepend n y ⁅x,z⁆ := by
  let a (m : ℕ) := LieModule.toEnd K L (W m) x
  have h : (a (n+1)).comp (wedgePrepend n y) =
      wedgePrepend n ⁅x,y⁆ + (wedgePrepend n y).comp (a n) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change ⁅x, wedgePrepend n y (exteriorPower.ιMulti K n v)⁆ =
      wedgePrepend n ⁅x,y⁆ (exteriorPower.ιMulti K n v) +
        wedgePrepend n y ⁅x, exteriorPower.ιMulti K n v⁆
    rw [wedgePrepend_generator, BGG.ExteriorPowerAction.lie_wedge,
      Fin.sum_univ_succ, BGG.ExteriorPowerAction.lie_wedge, map_sum]
    simp [wedgePrepend_generator, Matrix.vecCons, Fin.update_cons_zero, ← Fin.cons_update]
  exact DFunLike.congr_fun h z

def freeCartanQ (n : ℕ) (x : L) : Module.End K (U ⊗[K] W n) :=
  TensorProduct.map ((LinearMap.mul K U).flip (ι x)) LinearMap.id -
    TensorProduct.map LinearMap.id (LieModule.toEnd K L (W n) x)

def freeCartanE (n : ℕ) (y : L) : (U ⊗[K] W n) →ₗ[K] U ⊗[K] W (n+1) :=
  TensorProduct.map LinearMap.id (wedgePrepend n y)

@[simp] theorem freeCartanQ_tmul (n : ℕ) (x : L) (u : U) (w : W n) :
    freeCartanQ n x (u ⊗ₜ[K] w) = (u * ι x) ⊗ₜ[K] w - u ⊗ₜ[K] ⁅x,w⁆ := by
  simp [freeCartanQ]

@[simp] theorem freeCartanE_tmul (n : ℕ) (y : L) (u : U) (w : W n) :
    freeCartanE n y (u ⊗ₜ[K] w) = u ⊗ₜ[K] wedgePrepend n y w := by
  simp [freeCartanE]

theorem freeCartanQ_reverse_commutator (n : ℕ) (x y : L) :
    (freeCartanQ n y).comp (freeCartanQ n x) -
      (freeCartanQ n x).comp (freeCartanQ n y) = freeCartanQ (K := K) n ⁅x,y⁆ := by
  apply TensorProduct.ext'
  intro u w
  have h := (UniversalEnvelopingAlgebra.ι K).map_lie x y
  change ι ⁅x,y⁆ = ι x * ι y - ι y * ι x at h
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, freeCartanQ_tmul, map_sub,
    h, mul_sub, TensorProduct.sub_tmul, mul_assoc]
  rw [show ⁅⁅x,y⁆,w⁆ = ⁅x,⁅y,w⁆⁆ - ⁅y,⁅x,w⁆⁆ by rw [leibniz_lie x y w]; abel,
    TensorProduct.tmul_sub]
  abel

theorem freeCartanQ_insert (n : ℕ) (x y : L) :
    (freeCartanQ (n+1) x).comp (freeCartanE n y) =
      (freeCartanE n y).comp (freeCartanQ n x) - freeCartanE (K := K) n ⁅x,y⁆ := by
  apply TensorProduct.ext'
  intro u w
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, freeCartanE_tmul,
    freeCartanQ_tmul, map_sub, exterior_ad_prepend, TensorProduct.tmul_add]
  abel

end BGG.CEAugmentation
