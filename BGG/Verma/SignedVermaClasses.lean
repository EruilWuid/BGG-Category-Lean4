import BGG.Verma.KostantStabilization
import BGG.CategoryO.Grothendieck

/-! Humphreys §§2.2--2.4 in the integral character lattice and K₀.
The coefficients are indexed by actual orbit labels. -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma.SignedVermaClasses
open BGG.Weight GrothendieckGroup Module LieAlgebra.IsKilling
open scoped Classical
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
attribute [local instance] FiniteWeylCharacter.finiteAut FiniteWeylCharacter.finiteWeyl
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "ℓ" => RootWords.length (rootSystem H) Δ
local notation "dot" => Center.dotAction H Δ
local notation "M" => vermaCharacterBasis H Δ
local notation "V" => vermaBasis H Δ
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
include hlam

theorem character_expansion :
    simpleCharacterBasis H Δ lam = ∑ w : W, (-1:ℤ)^(ℓ w) • M (dot w.val lam) := by
  apply Subtype.ext
  funext μ
  change (simpleCharacterBasis H Δ lam).val μ =
    ((characterLattice H Δ).subtype (∑ w : W, (-1:ℤ)^(ℓ w) • M (dot w.val lam))) μ
  rw [simpleCharacterBasis_val,map_sum,Finset.sum_apply]
  simp only [map_zsmul,Submodule.subtype_apply,vermaCharacterBasis_val,Pi.smul_apply,smul_eq_mul,
    Verma.formalCharacter_translation]
  exact KostantStabilization.kostant_sum H Δ lam hlam μ

theorem class_expansion :
    simpleBasis H Δ lam = ∑ w : W, (-1:ℤ)^(ℓ w) • V (dot w.val lam) := by
  rw [simpleBasis,Basis.map_apply,character_expansion H Δ lam hlam,map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_zsmul,vermaBasis,Basis.map_apply]

theorem coefficient (w : W) :
    (V).repr (simpleBasis H Δ lam) (dot w.val lam) = (-1:ℤ)^(ℓ w) := by
  change (V).coord (dot w.val lam) (simpleBasis H Δ lam) = _
  rw [class_expansion H Δ lam hlam,map_sum,Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
  · rw [map_zsmul,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same,smul_eq_mul,mul_one]
  · intro v _ hv
    have hne : dot w.val lam ≠ dot v.val lam := fun h =>
      hv ((dominant_weylDot_injective H Δ hlam h).symm)
    rw [map_zsmul,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_of_ne hne,smul_zero]

theorem outside (μ : H →ₗ[K] K) (hμ : ¬∃ w : W, dot w.val lam = μ) :
    (V).repr (simpleBasis H Δ lam) μ = 0 := by
  change (V).coord μ (simpleBasis H Δ lam) = _
  rw [class_expansion H Δ lam hlam,map_sum]
  apply Finset.sum_eq_zero
  intro w _
  have hne : μ ≠ dot w.val lam := fun h => hμ ⟨w,h.symm⟩
  rw [map_zsmul,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_of_ne hne,smul_zero]

end BGG.Verma.SignedVermaClasses
