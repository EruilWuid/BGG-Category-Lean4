import BGG.Verma.BottNegativeHom
import BGG.Center.VermaCharacterCore

noncomputable section
namespace BGG.Verma.BottCartanAction
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular CategoryTheory CategoryTheory.Limits
open WeakBGGCanonicalBiproduct BottNegativeHom
open scoped Classical BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts CEAugmentation.freeTrivialModule
  NegativeHomTrivial.negativeModule NegativeHomTrivial.trivialComm lieRingModule lieModule
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "N" => UniversalEnvelopingAlgebra K (nNeg H Δ)

theorem coefficient_cartan (μ : H →ₗ[K] K) (h : H) (v : Space H Δ μ) :
    NegativeHomTrivial.coefficient H Δ μ (UniversalEnvelopingAlgebra.ι K (h : L) • v) =
      μ h * NegativeHomTrivial.coefficient H Δ μ v := by
  let c := Center.highestCoefficient H Δ μ
  have hh : c.comp (LieModule.toEnd K H (Space H Δ μ) h) = μ h • c := by
    apply (monomialBasis H Δ μ).ext
    intro w
    change c ⁅h,monomialBasis H Δ μ w⁆ = μ h • c (monomialBasis H Δ μ w)
    rw [monomialBasis_weight,map_smul]
    by_cases hw : w.val = []
    · simp [monomialWeight,negativeWordWeight,hw]
    · have hc : c (monomialBasis H Δ μ w) = 0 := by
        obtain ⟨i,l,he⟩ := List.exists_cons_of_ne_nil hw
        change Center.augmentation (pbwEquiv H Δ μ (monomialBasis H Δ μ w)) = 0
        rw [monomialBasis, Basis.map_apply, LinearEquiv.apply_symm_apply, PBW.orderedMonomialBasis_apply,
          he, PBW.word_cons, map_mul, Center.augmentation_iota, zero_mul]
      rw [hc,smul_zero,smul_zero]
  exact DFunLike.congr_fun hh v

variable (lam : H →ₗ[K] K)

def chainCartan (n : ℕ) (h : H) (v : BottNegativeResolution.term H Δ lam n) :
    BottNegativeResolution.term H Δ lam n :=
  (UniversalEnvelopingAlgebra.ι K (h : L) •
    (show (WeakBGGCanonicalBiproduct.term H Δ lam n).obj from v) :
      (WeakBGGCanonicalBiproduct.term H Δ lam n).obj)

def act (n : ℕ) (h : H) : Module.End K (Cochains H Δ lam n) := by
  let e := coordinates H Δ lam n
  let diag : (Layer H Δ n → K) →ₗ[K] (Layer H Δ n → K) :=
    { toFun := fun c w => -(Center.dotAction H Δ w.val.val lam h) * c w
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp [mul_left_comm,smul_eq_mul] }
  exact e.symm.toLinearMap.comp (diag.comp e.toLinearMap)

theorem coordinate_act (n : ℕ) (h : H) (f : Cochains H Δ lam n) (w : Layer H Δ n) :
    coordinates H Δ lam n (act H Δ lam n h f) w =
      -(Center.dotAction H Δ w.val.val lam h) * coordinates H Δ lam n f w := by
  change coordinates H Δ lam n ((coordinates H Δ lam n).symm _) w = _
  rw [LinearEquiv.apply_symm_apply]; rfl

theorem precomposition_identity (n : ℕ) (h : H) (f : Cochains H Δ lam n)
    (v : BottNegativeResolution.term H Δ lam n) :
    act H Δ lam n h f v = -f (chainCartan H Δ lam n h v) := by
  letI := Fintype.ofFinite (Layer H Δ n)
  rw [map_decompose H Δ lam n (act H Δ lam n h f) v, map_decompose H Δ lam n f (chainCartan H Δ lam n h v),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro w _
  let μ := Center.dotAction H Δ w.val.val lam
  let p := (biproduct.π (summand H Δ lam) w).hom.hom
  let z : Space H Δ μ := proj H Δ lam w v
  have hz : proj H Δ lam w (chainCartan H Δ lam n h v) = UniversalEnvelopingAlgebra.ι K (h : L) • z :=
    p.map_smul _ _
  rw [hz]
  let u := (incl H Δ lam w).hom
  change ((act H Δ lam n h f).comp u) z = -(f.comp u) (UniversalEnvelopingAlgebra.ι K (h : L) • z)
  refine (NegativeHomTrivial.apply_eq H Δ μ ((act H Δ lam n h f).comp u) z).trans ?_
  refine Eq.trans ?_ (congrArg Neg.neg (NegativeHomTrivial.apply_eq H Δ μ (f.comp u) (UniversalEnvelopingAlgebra.ι K (h : L) • z))).symm
  rw [coefficient_cartan]
  change NegativeHomTrivial.coefficient H Δ μ z * coordinates H Δ lam n (act H Δ lam n h f) w =
    -(μ h * NegativeHomTrivial.coefficient H Δ μ z * coordinates H Δ lam n f w)
  rw [coordinate_act]
  dsimp [μ]
  ring

set_option maxHeartbeats 600000 in def representation (n : ℕ) : H →ₗ⁅K⁆ Module.End K (Cochains H Δ lam n) where
  toFun := act H Δ lam n
  map_add' h k := by
    apply LinearMap.ext; intro f
    apply (coordinates H Δ lam n).injective
    funext w
    simp [coordinate_act,map_add,neg_add,mul_add,add_mul] <;> ring
  map_smul' r h := by
    apply LinearMap.ext; intro f
    apply (coordinates H Δ lam n).injective
    funext w
    simp [coordinate_act,smul_eq_mul,mul_assoc] <;> ring
  map_lie' := by
    intro h k
    letI := (generatorBasis H Δ).isLieAbelian_cartan
    rw [trivial_lie_zero H H, Ring.lie_def]
    apply LinearMap.ext; intro f
    apply (coordinates H Δ lam n).injective
    funext w
    simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub, Pi.sub_apply, coordinate_act, map_zero, neg_zero, zero_mul]; ring

end BGG.Verma.BottCartanAction
