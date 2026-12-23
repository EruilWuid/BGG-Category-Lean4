import BGG.Center.WeylPolynomialAction
import BGG.Center.RootWallPolynomial
import BGG.Weight.WeylInversions

noncomputable section
namespace BGG.Center.WeylDimensionAlternant
open LieAlgebra.IsKilling BGG.Weight MvPolynomial
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "A" => MvPolynomial Δ.support K
local instance finiteAut : Finite (rootSystem H).Aut := rootAutomorphism_finite _
local instance fintypeW : Fintype (rootSystem H).weylGroup := Fintype.ofFinite _

def toSimple : (rootSystem H).weylGroup →* simpleReflectionGroup H Δ :=
  (MulEquiv.subgroupCongr (simpleReflectionGroup_eq_weylGroup H Δ).symm).toMonoidHom

def action : (rootSystem H).weylGroup →* Module.End K A := (ordinaryPolynomialAction H Δ).comp (toSimple H Δ)

def alternate (p : A) : A := ∑ w : (rootSystem H).weylGroup, ((-1 : K)^weylLength H Δ w) • action H Δ w⁻¹ p

theorem alternate_simple (p : A) (i : Δ.support) :
    action H Δ (weylSimple H Δ i) (alternate H Δ p) = -alternate H Δ p := by
  classical
  let s := weylSimple H Δ i
  let f := fun w : (rootSystem H).weylGroup => ((-1 : K)^weylLength H Δ w) • action H Δ w⁻¹ p
  have sign (w : (rootSystem H).weylGroup) : (-1 : K)^weylLength H Δ w = -(-1 : K)^weylLength H Δ (w*s) := by
    rcases weylLength_mul_simple H Δ w i with h | h
    · change weylLength H Δ (w*s) = _ at h
      rw [h,pow_succ]; ring
    · change weylLength H Δ (w*s)+1 = _ at h
      rw [← h,pow_succ]; ring
  have hf (w : (rootSystem H).weylGroup) : action H Δ s (f w) = -f (w*s) := by
    have hr : (w*s)⁻¹ = s*w⁻¹ := by rw [mul_inv_rev,show s⁻¹=s from weylSimple_inv H Δ i]
    change action H Δ s (_ • _) = -(_ • action H Δ (w*s)⁻¹ p)
    rw [map_smul,hr,map_mul,Module.End.mul_apply,sign w,neg_smul]
  change action H Δ s (∑ w : (rootSystem H).weylGroup, f w) = -∑ w : (rootSystem H).weylGroup, f w
  rw [map_sum]
  simp_rw [hf]
  rw [Finset.sum_neg_distrib]
  exact congrArg Neg.neg (Equiv.sum_comp (Equiv.mulRight s) f)

def polynomial (h : H) (n : ℕ) : A := alternate H Δ (affineCartanPolynomial H Δ h 0 ^ n)

private theorem action_power (w : (rootSystem H).weylGroup) (h : H) (n : ℕ) :
    action H Δ w (affineCartanPolynomial H Δ h 0 ^ n) =
      cartanPolynomialGenerator H Δ (ordinaryCartanAction H Δ (toSimple H Δ w) h) ^ n := by
  simp only [affineCartanPolynomial,map_zero,add_zero]
  change linearPolynomialMap (cartanBasis H Δ) _ ((cartanBasis H Δ).constr K X h ^ n) = _
  rw [map_pow, linearPolynomialMap_generator]
  rfl

theorem evaluation (μ : H →ₗ[K] K) (h : H) (n : ℕ) :
    aeval (weightCoordinates H Δ μ) (polynomial H Δ h n) =
      ∑ w : (rootSystem H).weylGroup, (-1 : K)^weylLength H Δ w * μ (ordinaryCartanAction H Δ (toSimple H Δ w⁻¹) h)^n := by
  simp only [polynomial, alternate, action_power, map_sum, map_smul, map_pow,
    eval_cartanPolynomialGenerator, smul_eq_mul]

theorem degree_le (h : H) (n : ℕ) : (polynomial H Δ h n).totalDegree ≤ n := by
  unfold polynomial alternate
  apply totalDegree_finsetSum_le
  intro w _
  apply (totalDegree_smul_le _ _).trans
  rw [action_power]
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left n (cartanPolynomialGenerator_degree H Δ _))

theorem simple_wall (μ : H →ₗ[K] K) (h : H) (n : ℕ) (i : Δ.support)
    (hμ : μ ((rootSystem H).coroot i) = 0) :
    aeval (weightCoordinates H Δ μ) (polynomial H Δ h n) = 0 := by
  let s := weylSimple H Δ i
  let g := toSimple H Δ s
  have hg : g = ⟨RootPairing.Equiv.reflection (rootSystem H) i,
      Subgroup.subset_closure (Set.mem_range_self i)⟩ := Subtype.ext rfl
  let ev : A →ₐ[K] K := aeval (weightCoordinates H Δ μ)
  have hfixed (v : H) : μ (ordinaryCartanAction H Δ g v) = μ v := by
    rw [hg,ordinaryCartanAction_simpleReflection,map_sub,map_smul,hμ,smul_zero,sub_zero]
  have hinv (w : (rootSystem H).weylGroup) :
      ev (action H Δ s (action H Δ w (affineCartanPolynomial H Δ h 0 ^ n))) =
        ev (action H Δ w (affineCartanPolynomial H Δ h 0 ^ n)) := by
    rw [action_power]
    change ev (linearPolynomialMap (cartanBasis H Δ) _ ((cartanBasis H Δ).constr K X _ ^ n)) = _
    rw [map_pow,linearPolynomialMap_generator]
    let v := ordinaryCartanAction H Δ (toSimple H Δ w) h
    simp only [map_pow]
    change ev (cartanPolynomialGenerator H Δ (ordinaryCartanAction H Δ g v)) ^ n =
      ev (cartanPolynomialGenerator H Δ v) ^ n
    simpa only [ev,eval_cartanPolynomialGenerator] using congrArg (· ^ n) (hfixed v)
  have hs := congrArg ev (alternate_simple H Δ (affineCartanPolynomial H Δ h 0 ^ n) i)
  rw [map_neg] at hs
  change ev (action H Δ s (alternate H Δ _)) = -ev (alternate H Δ _) at hs
  simp only [alternate,map_sum,map_smul,hinv] at hs
  change ev (alternate H Δ _) = 0
  unfold alternate
  simp only [map_sum,map_smul]
  linear_combination (norm := ring_nf) (1/2 : K) * hs

end BGG.Center.WeylDimensionAlternant
