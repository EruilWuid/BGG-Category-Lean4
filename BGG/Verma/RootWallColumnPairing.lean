import BGG.Verma.RootWallColumn
import BGG.Center.RootWallDivisibility

/-! The selected columns pair to zero on the wall. We use the actual
image of the singular vector and evaluate every coordinate of the product. -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma
open BGG.PBW LieAlgebra
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
attribute [local instance] lieRingModule lieModule
local notation "N" => finrank K (nNeg H Δ)
local notation "I" => Fin (N)
local notation "W" => OrderedWord (N)
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "UB" => UniversalEnvelopingAlgebra K (bNeg H Δ)
local notation "P" => MvPolynomial Δ.support K
local notation "G" => generatorBasis H Δ
local notation "b" => negativeRootBasis H Δ
local notation "B" => orderedMonomialBasis (b)
local notation "F" => wordFiltration (b)
local notation "Y" => Center.negativeSimple H Δ
local notation "j₋" => envelopingMap (LieSubalgebra.incl (nNeg H Δ))
local notation "jᵦ" => envelopingMap (LieSubalgebra.incl (bNeg H Δ))

variable [IsAlgClosed K]

theorem weightWordBasis_coordinate (μ ν : Wt)
    (v : LieModule.weightSpace (Space H Δ μ) (μ+ν)) (i : WeightWords H Δ ν) :
    (weightWordBasis H Δ μ ν).equivFun v i =
      negativeCoefficient H Δ i.val (pbwEquiv H Δ μ v) := by
  let X := (LieModule.weightSpace (Space H Δ μ) (μ+ν)).toSubmodule
  have he : (weightWordBasis H Δ μ ν).coord i =
      (negativeCoefficient H Δ i.val).comp ((pbwEquiv H Δ μ).toLinearMap.comp X.subtype) := by
    apply (weightWordBasis H Δ μ ν).ext
    intro j
    change (weightWordBasis H Δ μ ν).coord i (weightWordBasis H Δ μ ν j) =
      negativeCoefficient H Δ i.val (pbwEquiv H Δ μ (weightWordBasis H Δ μ ν j))
    rw [weightWordBasis_coe,monomialBasis,Basis.map_apply,LinearEquiv.apply_symm_apply]
    simp only [negativeCoefficient,Basis.coord_apply,Basis.repr_self,
      Finsupp.single_apply,Subtype.ext_iff]
  exact DFunLike.congr_fun he v

theorem wallColumn_gram_zero (ν α μ : Wt) (hα : α ≠ 0)
    (p : RaisingWords H Δ (-α) → P) (u : WeightWords H Δ (ν+α))
    (f : Space H Δ (μ + -α) →ₗ[U] Space H Δ μ) (hf : f ≠ 0)
    (he : pbwEquiv H Δ μ (f (generator H Δ (μ+ -α))) = negativeFamily H Δ (-α) p μ) :
    (weightShapovalovMatrix H Δ μ ν).mulVec
      (fun i => MvPolynomial.aeval (Center.weightCoordinates H Δ μ)
        (wallColumn H Δ ν α p u i)) = 0 := by
  have hw : monomialBasis H Δ (μ+ -α) u.val ∈
      LieModule.weightSpace (Space H Δ (μ+ -α)) (μ+ν) := by
    rw [LieModule.mem_weightSpace]
    intro h
    have hw' : monomialWeight H Δ (μ+ -α) u.val = μ+ν := by
      rw [monomialWeight,u.property]; abel
    rw [monomialBasis_weight,hw']
  let v := homOnWeightSpace H Δ f (μ+ν) ⟨_,hw⟩
  have hne : μ+ -α ≠ μ := fun h => hα (neg_eq_zero.mp (add_eq_left.mp h))
  have hv : (v : Space H Δ μ) ∈ maximalSubmodule H Δ μ :=
    hom_range_le_maximal_of_ne H Δ f (hom_injective H Δ f hf) hne
      ⟨monomialBasis H Δ (μ+ -α) u.val,rfl⟩
  have hc : (fun i => MvPolynomial.aeval (Center.weightCoordinates H Δ μ)
      (wallColumn H Δ ν α p u i)) = (weightWordBasis H Δ μ ν).equivFun v := by
    funext i
    rw [wallColumn_eval,weightWordBasis_coordinate H Δ μ ν v i]
    change _ = negativeCoefficient H Δ i.val
      (pbwEquiv H Δ μ (f (monomialBasis H Δ (μ+ -α) u.val)))
    rw [pbwEquiv_hom,he,monomialBasis,Basis.map_apply,LinearEquiv.apply_symm_apply]
  rw [hc]
  exact weightShapovalovMatrix_mulVec_eq_zero H Δ μ ν v hv

theorem wallColumn_pairing_dvd (ν α : Wt) (hα : α ≠ 0) (a : H.root) (r : ℕ)
    (p : RaisingWords H Δ (-α) → P)
    (hf : ∀ μ : Wt, (μ+Center.rho H Δ) ((rootSystem H).coroot a) = (r:K) →
        ∃ f : Space H Δ (μ+ -α) →ₗ[U] Space H Δ μ,
          f ≠ 0 ∧ pbwEquiv H Δ μ (f (generator H Δ (μ+ -α))) = negativeFamily H Δ (-α) p μ)
    (u : WeightWords H Δ (ν+α)) (i : WeightWords H Δ ν) :
    Center.rootWallPolynomial H Δ a r ∣
      (((shapovalovMatrix H Δ ν).map (Center.cartanPolynomial H Δ)).mulVec
        (wallColumn H Δ ν α p u)) i := by
  apply rootWallPolynomial_dvd_of_vanish
  intro μ hμ
  obtain ⟨f,hf₀,he⟩ := hf μ hμ
  have hz := wallColumn_gram_zero H Δ ν α μ hα p u f hf₀ he
  rw [← Center.polynomialShapovalovMatrix_specialize] at hz
  simpa only [Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul,Pi.zero_apply] using
    congrFun hz i

end BGG.Verma
