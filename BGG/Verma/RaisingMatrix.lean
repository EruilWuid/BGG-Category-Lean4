import BGG.Verma.UniversalVermaAction
import BGG.Verma.Character
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Finite polynomial matrices for all simple raising operators on an actual Verma weight fiber. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
attribute [local instance] lieRingModule lieModule
local notation "W" => PBW.OrderedWord (finrank K (nNeg H Δ))
local notation "P" => MvPolynomial Δ.support K

/-- Finite PBW words in a prescribed negative weight fiber. -/
abbrev RaisingWords (ν : H →ₗ[K] K) := {w : W // negativeWordWeight H Δ w.val = ν}

instance raisingWordsFintype (ν : H →ₗ[K] K) : Fintype (RaisingWords H Δ ν) :=
  @Fintype.ofFinite _ (negativePartition_finite H Δ ν)

/-- The selected negative PBW words span the actual Verma weight space, over the original field. -/
theorem raisingWordSpan_eq (μ ν : H →ₗ[K] K) :
    Submodule.span K (Set.range (fun w : RaisingWords H Δ ν => monomialBasis H Δ μ w.val)) =
      (LieModule.weightSpace (Space H Δ μ) (μ+ν)).toSubmodule := by
  rw [weightSpace_eq_span_basis (monomialBasis H Δ μ) (monomialWeight H Δ μ)
    (monomialBasis_weight H Δ μ)]
  congr 1
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w.val,by change μ + negativeWordWeight H Δ w.val.val = μ+ν; rw [w.property],rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨w,add_left_cancel hw⟩,rfl⟩

/-- A finite basis for the actual weight space without an algebraic-closure hypothesis. -/
def raisingWordBasis (μ ν : H →ₗ[K] K) :
    Basis (RaisingWords H Δ ν) K (LieModule.weightSpace (Space H Δ μ) (μ+ν)) :=
  (Basis.span ((monomialBasis H Δ μ).linearIndependent.comp _ Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (raisingWordSpan_eq H Δ μ ν))

@[simp] theorem raisingWordBasis_coe (μ ν : H →ₗ[K] K) (w : RaisingWords H Δ ν) :
    ((raisingWordBasis H Δ μ ν w : LieModule.weightSpace (Space H Δ μ) (μ+ν)) : Space H Δ μ) =
      monomialBasis H Δ μ w.val := by
  simp only [raisingWordBasis,Basis.map_apply,Basis.span_apply]
  rfl

/-- Coordinates in a fixed negative weight fiber are interpreted as actual Verma vectors. -/
def raisingInput (μ ν : H →ₗ[K] K) : (RaisingWords H Δ ν → K) ≃ₗ[K]
    LieModule.weightSpace (Space H Δ μ) (μ+ν) :=
  (raisingWordBasis H Δ μ ν).equivFun.symm

/-- The input vector is the finite linear combination of actual PBW monomials. -/
theorem raisingInput_sum (μ ν : H →ₗ[K] K) (c : RaisingWords H Δ ν → K) :
    (raisingInput H Δ μ ν c : Space H Δ μ) = ∑ j, c j • monomialBasis H Δ μ j.val := by
  simp only [raisingInput,Basis.equivFun_symm_apply]
  change (LieModule.weightSpace (Space H Δ μ) (μ+ν)).toSubmodule.subtype
    (∑ j, c j • raisingWordBasis H Δ μ ν j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  congr 1
  exact raisingWordBasis_coe H Δ μ ν j

/-- A common finite set contains every polynomial output of every simple raising operator. -/
theorem raising_finite_support (ν : H →ₗ[K] K) : ∃ S : Finset W,
    ∀ (i : Δ.support) (j : RaisingWords H Δ ν) (w : W), w ∉ S →
      vermaActionPolynomial H Δ (UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e i)) w
        (PBW.orderedMonomialBasis (negativeRootBasis H Δ) j.val) = 0 := by
  classical
  have hs (p : Δ.support × RaisingWords H Δ ν) := vermaCoefficientPolynomial_finite_support H Δ
    (UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e p.1) *
      envelopingMap (nNeg H Δ).incl (PBW.orderedMonomialBasis (negativeRootBasis H Δ) p.2.val))
  choose S hS using hs
  refine ⟨Finset.univ.biUnion S, ?_⟩
  intro i j w hw
  apply hS (i,j) w
  intro hmem
  exact hw (Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,hmem⟩)

/-- Fix one such finite output set, independent of the highest weight. -/
def raisingSupport (ν : H →ₗ[K] K) : Finset W := (raising_finite_support H Δ ν).choose

/-- The polynomial matrix stacks all simple raising operators on the finite input fiber. -/
def raisingMatrix (ν : H →ₗ[K] K) :
    Matrix (Δ.support × ↥(raisingSupport H Δ ν)) (RaisingWords H Δ ν) P :=
  fun r j => vermaActionPolynomial H Δ (UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e r.1))
    r.2.val (PBW.orderedMonomialBasis (negativeRootBasis H Δ) j.val)

/-- Every entry specializes to the corresponding actual raised PBW coefficient. -/
theorem raisingMatrix_entry (μ ν : H →ₗ[K] K)
    (r : Δ.support × ↥(raisingSupport H Δ ν)) (j : RaisingWords H Δ ν) :
    MvPolynomial.aeval (fun i => μ ((generatorBasis H Δ).h' i)) (raisingMatrix H Δ ν r j) =
      negativeCoefficient H Δ r.2.val (pbwEquiv H Δ μ
        (UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e r.1) • monomialBasis H Δ μ j.val)) := by
  rw [raisingMatrix,vermaActionPolynomial_specialize]
  rfl

/-- Specialization of matrix multiplication gives all retained PBW coefficients of the raised input. -/
theorem raisingMatrix_mulVec (μ ν : H →ₗ[K] K) (c : RaisingWords H Δ ν → K)
    (r : Δ.support × ↥(raisingSupport H Δ ν)) :
    ((raisingMatrix H Δ ν).map (MvPolynomial.aeval (fun i => μ ((generatorBasis H Δ).h' i)))).mulVec c r =
      negativeCoefficient H Δ r.2.val (pbwEquiv H Δ μ
        (UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e r.1) • (raisingInput H Δ μ ν c : Space H Δ μ))) := by
  classical
  rw [raisingInput_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, raisingMatrix_entry, Finset.smul_sum,
    smul_comm (UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e r.1)),
    map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- Vanishing of the finite matrix is equivalent to annihilation by every actual simple raising operator. -/
theorem raisingMatrix_kernel_iff (μ ν : H →ₗ[K] K) (c : RaisingWords H Δ ν → K) :
    ((raisingMatrix H Δ ν).map (MvPolynomial.aeval (fun i => μ ((generatorBasis H Δ).h' i)))).mulVec c = 0 ↔
      ∀ i : Δ.support, UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e i) •
        (raisingInput H Δ μ ν c : Space H Δ μ) = 0 := by
  classical
  constructor
  · intro he i
    apply (pbwEquiv H Δ μ).injective
    apply (PBW.orderedMonomialBasis (negativeRootBasis H Δ)).ext_elem
    intro w
    change negativeCoefficient H Δ w (pbwEquiv H Δ μ
      (UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e i) • (raisingInput H Δ μ ν c : Space H Δ μ))) = _
    rw [map_zero,map_zero]
    by_cases hw : w ∈ raisingSupport H Δ ν
    · have hr := congrFun he (i,⟨w,hw⟩)
      simpa only [raisingMatrix_mulVec,Pi.zero_apply,Finsupp.zero_apply] using hr
    · rw [raisingInput_sum]
      simp only [Finset.smul_sum,smul_comm (UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e i)),
        map_sum,map_smul]
      apply Finset.sum_eq_zero
      intro j _
      have hz := (raising_finite_support H Δ ν).choose_spec i j w hw
      have hs := vermaActionPolynomial_specialize H Δ μ
        (UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e i)) w
        (PBW.orderedMonomialBasis (negativeRootBasis H Δ) j.val)
      rw [hz,map_zero] at hs
      change c j • negativeCoefficient H Δ w (pbwEquiv H Δ μ
        (UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e i) •
          (pbwEquiv H Δ μ).symm (PBW.orderedMonomialBasis (negativeRootBasis H Δ) j.val))) = 0
      rw [← hs,smul_zero]
  · intro he
    funext r
    rw [raisingMatrix_mulVec,he,map_zero,map_zero]
    rfl

end BGG.Verma


