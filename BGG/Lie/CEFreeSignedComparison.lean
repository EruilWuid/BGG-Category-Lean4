import BGG.Lie.ChevalleyNilradicalEnveloping
import BGG.Lie.CEFreeNaturality
import BGG.Lie.CENegativeWeightedResolution

/-! The signed transpose compares the actual positive and negative free CE complexes. -/

noncomputable section

namespace BGG.CEFreeSignedComparison

open LieAlgebra.IsKilling BGG.Lie.RootTriangular CEAugmentation
open scoped TensorProduct ModuleCat.Algebra

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "θ" => Chevalley.nilradicalEquiv H Δ
local notation "U₊" => UniversalEnvelopingAlgebra K (nPos H Δ)
local notation "U₋" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "A" n => (⋀[K]^n (nPos H Δ))
local notation "B" n => (⋀[K]^n (nNeg H Δ))

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- Apply the signed transpose to each exterior factor. -/
def exteriorEquiv (n : ℕ) : (A n) ≃ₗ[K] (B n) :=
  LinearEquiv.ofLinear (exteriorPower.map n (θ).toLinearMap)
    (exteriorPower.map n (θ).symm.toLinearMap)
    (by
      rw [← exteriorPower.map_comp]
      have he : (θ).toLinearMap.comp (θ).symm.toLinearMap = LinearMap.id := by
        apply LinearMap.ext
        exact (θ).apply_symm_apply
      rw [he,exteriorPower.map_id])
    (by
      rw [← exteriorPower.map_comp]
      have he : (θ).symm.toLinearMap.comp (θ).toLinearMap = LinearMap.id := by
        apply LinearMap.ext
        exact (θ).symm_apply_apply
      rw [he,exteriorPower.map_id])

/-- Apply the signed transpose to the enveloping and exterior factors of a free term. -/
def termEquiv (n : ℕ) : (U₊ ⊗[K] (A n)) ≃ₗ[K] U₋ ⊗[K] (B n) :=
  TensorProduct.congr (Chevalley.signedEnvelopingEquiv H Δ).toLinearEquiv (exteriorEquiv H Δ n)

theorem termEquiv_eq (n : ℕ) :
    (termEquiv H Δ n).toLinearMap = freeChainMap (θ).toLieHom n := by
  apply TensorProduct.ext'
  intro a w
  change termEquiv H Δ n (a ⊗ₜ[K] w) = freeChainMap (θ).toLieHom n (a ⊗ₜ[K] w)
  rw [termEquiv,TensorProduct.congr_tmul,freeChainMap_tmul]
  rfl

/-- The comparison intertwines the actual left enveloping operations. -/
theorem termEquiv_smul (n : ℕ) (a : U₊) (z : U₊ ⊗[K] (A n)) :
    termEquiv H Δ n (a • z) = PBW.envelopingMap (θ).toLieHom a • termEquiv H Δ n z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b w =>
    change (termEquiv H Δ n).toLinearMap (a • (b ⊗ₜ[K] w)) =
      PBW.envelopingMap (θ).toLieHom a • (termEquiv H Δ n).toLinearMap (b ⊗ₜ[K] w)
    rw [termEquiv_eq]
    simp only [TensorProduct.smul_tmul',smul_eq_mul,freeChainMap_tmul,map_mul]
  | add b c hb hc => simp only [smul_add,map_add,hb,hc]

/-- The term comparison commutes with the two actual CE boundaries. -/
theorem termEquiv_boundary (n : ℕ) (z : U₊ ⊗[K] (A (n+1))) :
    termEquiv H Δ n (freeComplexD n z) = freeComplexD n (termEquiv H Δ (n+1) z) := by
  change (termEquiv H Δ n).toLinearMap (freeComplexD n z) =
    freeComplexD n ((termEquiv H Δ (n+1)).toLinearMap z)
  rw [termEquiv_eq,termEquiv_eq]
  exact LinearMap.congr_fun (freeChainMap_boundary (θ).toLieHom n) z

end BGG.CEFreeSignedComparison