import BGG.Lie.CENegativeWeightedResolution
import BGG.Lie.CEFreeProjectiveResolution

/-! The actual negative Chevalley–Eilenberg augmentation is Cartan equivariant. -/

noncomputable section

namespace BGG.CENegativeCartan

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular CEAugmentation
open scoped ModuleCat.Algebra TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] CEAugmentation.freeTrivialModule
  CENegativeCartan.envelopingLieRing CENegativeCartan.envelopingLieModule
  CENegativeCartan.nilradicalLieRing CENegativeCartan.nilradicalLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "V" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "T" => ModuleCat.of V K
local notation "ε" => (Center.augmentation : V →ₐ[K] K)
local notation "W₀" => (⋀[K]^0 (nNeg H Δ))

set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

private theorem augmentation_operator (h : H) (v : V) :
    ε (Enveloping.NegativeCartan.operator H Δ h v) = 0 := by
  let j := PBW.envelopingMap (nNeg H Δ).incl
  let ε' := (Center.augmentation : U →ₐ[K] K)
  have he : ε'.comp j = ε := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change ε' (j (UniversalEnvelopingAlgebra.ι K x)) = ε (UniversalEnvelopingAlgebra.ι K x)
    rw [PBW.envelopingMap_iota, Center.augmentation_iota, Center.augmentation_iota]
  rw [← he, AlgHom.comp_apply, Enveloping.NegativeCartan.inclusion_operator]
  simp [ε', Ring.lie_def, mul_comm]

private theorem freeAugmentation_tmul (v : V) (w : W₀) :
    freeAugmentation (v ⊗ₜ[K] w) = ε v * exteriorPower.zeroEquiv K (nNeg H Δ) w := by
  change ε (freeZeroEquiv (v ⊗ₜ[K] w)) = _
  rw [freeZeroEquiv, LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
    TensorProduct.AlgebraTensorModule.rid_tmul, LinearEquiv.refl_apply, map_smul] <;> exact mul_comm _ _

theorem freeAugmentation_operator (h : H) (z : V ⊗[K] W₀) :
    freeAugmentation (operator H Δ 0 h z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | tmul v w =>
    simp only [operator, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      ExteriorPowerAction.induced_degree_zero, LinearMap.zero_apply, TensorProduct.tmul_zero,
      add_zero, freeAugmentation_tmul H Δ, augmentation_operator H Δ, zero_mul]

private def trivialCartanRing (X : ModuleCat.{u} V) : LieRingModule H X :=
  LieRingModule.compLieHom X (0 : H →ₗ⁅K⁆ Module.End K X)

private def trivialCartanModule (X : ModuleCat.{u} V) :
    letI := trivialCartanRing H Δ X
    LieModule K H X :=
  LieModule.compLieHom X (0 : H →ₗ⁅K⁆ Module.End K X)

private theorem trivialCartanSemisimple (X : ModuleCat.{u} V) :
    letI := trivialCartanRing H Δ X
    letI := trivialCartanModule H Δ X
    WeightSemisimple K H X := by
  letI := trivialCartanRing H Δ X
  letI := trivialCartanModule H Δ X
  apply top_unique
  intro v _
  have hz : v ∈ LieModule.weightSpace X (0 : H →ₗ[K] K) := by
    rw [LieModule.mem_weightSpace]
    intro h
    change (0 : Module.End K X) v = (0 : H →ₗ[K] K) h • v
    simp
  exact (le_iSup (fun χ : H →ₗ[K] K => LieModule.weightSpace X χ) (0 : H →ₗ[K] K)) hz

/-- The trivial endpoint has weight zero and every negative generator acts by zero. -/
def trivialTerm : EnvelopingWeightedComplex.Term (negativeRootBasis H Δ) (negativeRootWeight H Δ) T where
  lieRing := trivialCartanRing H Δ T
  lie := trivialCartanModule H Δ T
  semisimple := trivialCartanSemisimple H Δ T
  shifts i := by
    intro χ v
    change ε (UniversalEnvelopingAlgebra.ι K (negativeRootBasis H Δ i)) * (v.val : K) ∈ _
    rw [Center.augmentation_iota, zero_mul]
    exact Submodule.zero_mem _

@[simp] theorem trivialTerm_lie (h : H) (c : T) :
    letI := (trivialTerm H Δ).lieRing
    ⁅h,c⁆ = 0 := rfl

/-- The degree-zero augmentation of the actual free resolution preserves weights. -/
theorem augmentation_preserves {m : ℕ} (b : Module.Basis (Fin m) K (nNeg H Δ)) :
    EnvelopingWeightedComplex.Preserves ((freeWeights H Δ).term 0) (trivialTerm H Δ)
      ((freeProjectiveResolution b).π.f 0) := by
  have he : (freeProjectiveResolution b).π.f 0 = ModuleCat.ofHom (freeAugmentation (K := K) (L := nNeg H Δ)) := by
    change freeAugmentationChainMap.f 0 = _
    rw [freeAugmentationChainMap, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
  rw [he]
  apply EnvelopingWeightedComplex.preserves_of_lie
  intro h z
  change freeAugmentation ((LieModule.toEnd K H (V ⊗[K] W₀) h) z) = 0
  rw [← operator_eq_lie]
  exact freeAugmentation_operator H Δ h z

end BGG.CENegativeCartan
