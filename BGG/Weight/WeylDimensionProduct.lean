import BGG.Weight.WeylDimensionMoment
import BGG.Weight.WeylLongestComplement
import BGG.Jantzen.DeformationNondegeneracy

/-! Weyl alternation of the product of shifted coroot pairings (§2.5). -/

noncomputable section
namespace BGG.Weight.WeylDimension

open LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Center
open BGG.Center.WeylReflectionPolynomial MvPolynomial
open scoped Classical

universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local notation "Φ" => rootSystem H
local notation "P" => RootWords.positiveRoots (rootSystem H) Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "ρ" => rho H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The shifted product, with each actual positive root occurring once. -/
def shiftedProduct (μ : H →ₗ[K] K) : K :=
  ∏ a ∈ P, (μ + ρ) ((Φ).coroot a)

/-- At zero this is the nonzero denominator of the dimension formula. -/
theorem shiftedProduct_zero_ne_zero [IsAlgClosed K] : shiftedProduct H Δ 0 ≠ 0 := by
  rw [shiftedProduct,zero_add]
  apply Finset.prod_ne_zero_iff.mpr
  intro a ha
  exact BGG.Jantzen.Deformation.rho_positive_coroot_ne_zero H Δ a (Finset.mem_filter.mp ha).2

/-- Evaluating a reflected coroot line amounts to applying the simple dot action
to the weight before shifting by rho. -/
theorem eval_reflect_rootLine (i : Δ.support) (μ : H →ₗ[K] K) (a : H.root) :
    aeval (weightCoordinates H Δ (μ + ρ)) (reflect H Δ i (rootLine H Δ a)) =
      (dotAction H Δ (weylSimple H Δ i).val μ + ρ) ((Φ).coroot a) := by
  have hc : (Φ).coroot i = (generatorBasis H Δ).h' i :=
    (Subtype.ext (generatorBasis_h H Δ i)).symm
  change _ = (dotAction H Δ (RootPairing.Equiv.reflection (Φ) i) μ + ρ) _
  rw [dotAction_simpleReflection, simpleDotWeight,rootLine,reflect_generator,map_sub,map_smul,
    line,eval_cartanPolynomialGenerator,eval_cartanPolynomialGenerator,hc]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    generatorBasis_baseSupp, rho_coroot, smul_eq_mul]
  ring

/-- Every simple dot reflection reverses the sign of the product. -/
theorem shiftedProduct_simple (i : Δ.support) (μ : H →ₗ[K] K) :
    shiftedProduct H Δ (dotAction H Δ (weylSimple H Δ i).val μ) = -shiftedProduct H Δ μ := by
  have h := congrArg (aeval (weightCoordinates H Δ (μ + ρ))) (reflect_discriminant H Δ i)
  rw [discriminant,map_prod,map_prod,map_neg,map_prod] at h
  simp only [eval_reflect_rootLine H Δ i μ] at h
  simp only [rootLine,eval_cartanPolynomialGenerator] at h
  exact h

/-- The product transforms by the sign of a simple word, reduced or otherwise. -/
theorem shiftedProduct_word (w : List Δ.support) (μ : H →ₗ[K] K) :
    shiftedProduct H Δ (dotAction H Δ (weylWord H Δ w).val μ) =
      (-1 : K)^w.length * shiftedProduct H Δ μ := by
  induction w with
  | nil =>
    change shiftedProduct H Δ (dotAction H Δ 1 μ) = (-1 : K)^0 * _
    rw [dotAction_one,pow_zero,one_mul]
  | cons i w ih =>
    change shiftedProduct H Δ
      (dotAction H Δ ((weylSimple H Δ i).val * (weylWord H Δ w).val) μ) = _
    rw [dotAction_mul,shiftedProduct_simple,ih,List.length_cons,pow_succ']
    ring

/-- The sign in a layer of the BGG resolution cancels the Weyl sign. -/
theorem signed_shiftedProduct (w : W) (μ : H →ₗ[K] K) :
    (-1 : K)^RootWords.length (Φ) Δ w * shiftedProduct H Δ (dotAction H Δ w.val μ) =
      shiftedProduct H Δ μ := by
  obtain ⟨a,ha,rfl⟩ := exists_weylReduced H Δ w
  rw [← weylLength_eq_rootWords_length,ha,shiftedProduct_word,← mul_assoc,← mul_pow]
  simp

end BGG.Weight.WeylDimension
