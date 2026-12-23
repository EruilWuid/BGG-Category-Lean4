import BGG.Lie.CEFreeComplex
import BGG.Enveloping.PBW.Blocks

noncomputable section
namespace BGG.CEAugmentation
open scoped TensorProduct
variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [LieRing M] [LieAlgebra K M]
variable (j : L →ₗ⁅K⁆ M)
local notation "UL" => UniversalEnvelopingAlgebra K L
local notation "UM" => UniversalEnvelopingAlgebra K M

def freeChainMap (n : ℕ) :
    UL ⊗[K] (⋀[K]^n L) →ₗ[K] UM ⊗[K] (⋀[K]^n M) :=
  TensorProduct.map (BGG.PBW.envelopingMap j).toLinearMap (exteriorPower.map n j.toLinearMap)

@[simp] theorem freeChainMap_tmul (n : ℕ) (u : UL) (z : ⋀[K]^n L) :
    freeChainMap j n (u ⊗ₜ[K] z) =
      BGG.PBW.envelopingMap j u ⊗ₜ[K] exteriorPower.map n j.toLinearMap z := by
  simp [freeChainMap]

theorem freeChainMap_usmul (n : ℕ) (u : UL) (z : UL ⊗[K] (⋀[K]^n L)) :
    freeChainMap j n (u • z) = BGG.PBW.envelopingMap j u • freeChainMap j n z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a w => simp [TensorProduct.smul_tmul', smul_eq_mul]
  | add a b ha hb => simp [smul_add, ha, hb]

private theorem natural_action (n : ℕ) (v : Fin (n+1) → L) :
    freeChainMap j n (freeActionWedge n (exteriorPower.ιMulti K (n+1) v)) =
      freeActionWedge n (exteriorPower.ιMulti K (n+1) (j ∘ v)) := by
  simp only [freeActionWedge_ιMulti, map_sum, map_zsmul, freeChainMap_tmul,
    BGG.PBW.envelopingMap_iota, exteriorPower.map_apply_ιMulti, Function.comp_apply] <;> rfl

private theorem natural_bracket [NeZero (2 : K)] (n : ℕ) (v : Fin (n+1) → L) :
    exteriorPower.map n j.toLinearMap (freeComplexBracket n (exteriorPower.ιMulti K (n+1) v)) =
      freeComplexBracket n (exteriorPower.ιMulti K (n+1) (j ∘ v)) := by
  cases n with
  | zero => simp [freeComplexBracket]
  | succ n =>
    simp only [freeComplexBracket, freeAlternatizedBracket_wedge, map_neg, map_sum, map_zsmul,
      exteriorPower.map_apply_ιMulti, Matrix.vecCons, Fin.comp_cons, Function.comp_apply,
      LieHom.coe_toLinearMap, j.map_lie] <;> rfl

theorem freeChainMap_boundary [NeZero (2 : K)] (n : ℕ) :
    (freeChainMap j n).comp (freeComplexD (n := n)) =
      (freeComplexD n).comp (freeChainMap j (n+1)) := by
  apply TensorProduct.ext'
  intro u z
  let t := TensorProduct.mk K UL (⋀[K]^(n+1) L) u
  have h : ((freeChainMap j n).comp (freeComplexD n)).comp t =
      ((freeComplexD n).comp (freeChainMap j (n+1))).comp t := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change freeChainMap j n (freeComplexD n (u ⊗ₜ[K] exteriorPower.ιMulti K (n+1) v)) =
      freeComplexD n (freeChainMap j (n+1) (u ⊗ₜ[K] exteriorPower.ιMulti K (n+1) v))
    simp only [freeComplexD_tmul, map_add, freeChainMap_usmul, freeChainMap_tmul,
      exteriorPower.map_apply_ιMulti, natural_action, natural_bracket, LieHom.coe_toLinearMap]
  exact DFunLike.congr_fun h z

end BGG.CEAugmentation
