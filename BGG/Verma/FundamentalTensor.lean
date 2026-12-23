import BGG.Verma.FiniteHighestWeightSummand
import BGG.Weight.FundamentalWeightSum
import BGG.Enveloping.TensorHomAdjunction
import BGG.Verma.WeakBGGAugmentation

/-! Every finite simple module splits from a tensor product of fundamental modules (§2.7). -/
noncomputable section
namespace BGG.Verma.FundamentalTensor
open Weight
open scoped ModuleCat.Algebra
open LieAlgebra.IsKilling BGG.Lie.RootTriangular Module
open scoped TensorProduct Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "HW" => HighestWeightQuotient.IsHighestWeight H (nPos H Δ)
local notation "V" => SimpleQuotient H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "ω" => Center.fundamentalWeight H Δ
local notation "wt" => fundamentalWordWeight H Δ
attribute [local instance] WeakBGGAugmentation.trivialModule WeakBGGAugmentation.trivialTower

/-- The empty word is the trivial module. Prepending a label tensors on the left
by its fundamental simple module with the diagonal enveloping action. -/
def word : List Δ.support → ModuleCat.{u} U
  | [] => ModuleCat.of U K
  | i :: a => (EnvelopingTensorHom.tensorFunctor (K := K) (L := L) (V (ω i))).obj (word a)

omit [IsAlgClosed K] in
/-- Bundling the enveloping action preserves finite dimensionality and
the highest-vector equations under canonical scalar restriction. -/
private theorem bundled_highest {M : Type u} [AddCommGroup M] [Module K M]
    [Module U M] [IsScalarTower K U M] [Module.Finite K M]
    (X : ModuleCat.{u} U) (f : M ≃ₗ[U] X) (lam : Wt) {x : M} (hx : x ≠ 0) (hw : HW lam x) :
    Module.Finite K X ∧ ∃ y : X, y ≠ 0 ∧ HW lam y := by
  refine ⟨Module.Finite.of_surjective (f.toLinearMap.restrictScalars K) f.surjective,
    f x,fun hz => hx (f.injective (hz.trans f.map_zero.symm)),?_,?_⟩
  · intro z
    rw [← f.map_smul,hw.1 z,f.map_zero]
  · intro h
    rw [← f.map_smul,hw.2 h]
    exact (f.restrictScalars K).map_smul _ _

/-- The tensor of the highest vectors realizes the word weight in the actual tensor product. -/
theorem word_highest (a : List Δ.support) :
    Module.Finite K (word H Δ a) ∧ ∃ v : word H Δ a, v ≠ 0 ∧ HW (wt a) v := by
  induction a with
  | nil =>
    rw [fundamentalWordWeight_nil]
    refine bundled_highest H Δ (word H Δ []) (LinearEquiv.refl U K) 0 (M := K) (x := 1) one_ne_zero ?_
    constructor
    · intro z
      change (Center.augmentation : U →ₐ[K] K) (UniversalEnvelopingAlgebra.ι K (z : L)) * 1 = 0
      rw [Center.augmentation_iota,zero_mul]
    · intro h
      change (Center.augmentation : U →ₐ[K] K) (UniversalEnvelopingAlgebra.ι K (h : L)) * 1 =
        (0 : Wt) h • (1 : K)
      rw [Center.augmentation_iota,zero_mul,LinearMap.zero_apply,zero_smul]
  | cons i a ih =>
    obtain ⟨hfin,v,hv,hV⟩ := ih
    let E := V (ω i)
    let N := word H Δ a
    let : Module.Finite K E := simpleQuotient_finite_of_dominantIntegral H Δ _
      (fundamentalWeight_dominantIntegral H Δ i)
    let : Module.Finite K N := hfin
    let := tensorEnvelopingModule (K := K) (L := L) (M := E) (N := N)
    let := tensorEnvelopingModule_isScalarTower (K := K) (L := L) (M := E) (N := N)
    have h := tensor_highestWeight H Δ (simpleGenerator_ne_zero H Δ (ω i)) hv
      (simpleGenerator_highest H Δ (ω i)) hV
    rw [fundamentalWordWeight_cons]
    exact bundled_highest H Δ (word H Δ (i::a)) (LinearEquiv.refl U (E ⊗[K] N))
      (ω i + wt a) (M := E ⊗[K] N) h.1 h.2

/-- A word contains its Cartan component as a split summand. -/
theorem word_summand (a : List Δ.support) :
    ∃ i : V (wt a) →ₗ[U] word H Δ a, ∃ p : word H Δ a →ₗ[U] V (wt a),
      p.comp i = LinearMap.id := by
  obtain ⟨hf,v,hv,hw⟩ := word_highest H Δ a
  let : Module.Finite K (word H Δ a) := hf
  obtain ⟨i,p,hp,_⟩ := finite_highestWeight_summand H Δ (wt a) hv hw
  exact ⟨i,p,hp⟩

/-- Every dominant integral simple occurs as a direct summand, and the
multiplicity of each tensor label is the corresponding coroot coordinate. -/
theorem dominant_summand (lam : Wt) (hlam : DominantIntegral H Δ lam) :
    ∃ a : List Δ.support, (∀ j, lam ((generatorBasis H Δ).h' j) = (a.count j : K)) ∧
      ∃ i : V lam →ₗ[U] word H Δ a, ∃ p : word H Δ a →ₗ[U] V lam, p.comp i = LinearMap.id := by
  obtain ⟨a,rfl⟩ := (dominantIntegral_iff_fundamentalWord H Δ lam).mp hlam
  exact ⟨a,fundamentalWordWeight_coroot H Δ a,word_summand H Δ a⟩

/-- Every finite-dimensional simple enveloping module is a summand of a finite
tensor product of copies of the fundamental modules. -/
theorem finite_simple_summand (M : Type*) [AddCommGroup M] [Module K M] [Module U M]
    [IsScalarTower K U M] [SMulCommClass U K M] [Module.Finite K M] [IsSimpleModule U M] :
    ∃ a : List Δ.support, ∃ i : M →ₗ[U] word H Δ a, ∃ p : word H Δ a →ₗ[U] M,
      p.comp i = LinearMap.id := by
  obtain ⟨lam,⟨e⟩⟩ := (isInCategoryO_of_finite H (nPos H Δ) (M := M)).exists_simpleQuotient_equiv H Δ
  let : Module.Finite K (V lam) := Module.Finite.of_surjective (e.toLinearMap.restrictScalars K) e.surjective
  obtain ⟨a,_,i,p,hp⟩ := dominant_summand H Δ lam (dominantIntegral_of_simpleQuotient_finite H Δ lam)
  refine ⟨a,i.comp e.toLinearMap,e.symm.toLinearMap.comp p,?_⟩
  apply LinearMap.ext
  intro x
  change e.symm (p (i (e x))) = x
  rw [show p (i (e x)) = e x from LinearMap.congr_fun hp (e x),e.symm_apply_apply]

end BGG.Verma.FundamentalTensor
