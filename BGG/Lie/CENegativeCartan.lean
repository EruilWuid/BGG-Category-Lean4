import BGG.Enveloping.NegativeCartan
import BGG.Enveloping.HomogeneousMaps
import BGG.Lie.CEFreeChain
import BGG.Lie.CEFreeNaturality
import BGG.Enveloping.Restriction
import BGG.Lie.ExteriorPowerWeights
import BGG.Weight.Tensor
import Mathlib.RingTheory.Flat.Basic

/-! The free negative Chevalley–Eilenberg boundary is equivariant for the actual Cartan operators. -/

noncomputable section

namespace BGG.CENegativeCartan

open LieAlgebra.IsKilling BGG.Lie.RootTriangular CEAugmentation
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

section Exterior

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Exterior powers preserve the intertwining relation for induced infinitesimal operators. -/
theorem exterior_induced_natural (n : ℕ) (f : M →ₗ[K] N)
    (a : Module.End K M) (b : Module.End K N) (h : f.comp a = b.comp f) :
    (exteriorPower.map n f).comp (ExteriorPowerAction.induced n a) =
      (ExteriorPowerAction.induced n b).comp (exteriorPower.map n f) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change exteriorPower.map n f (ExteriorPowerAction.induced n a (exteriorPower.ιMulti K n v)) =
    ExteriorPowerAction.induced n b (exteriorPower.map n f (exteriorPower.ιMulti K n v))
  simp only [ExteriorPowerAction.induced_wedge, map_sum, exteriorPower.map_apply_ιMulti]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.comp_update]
  exact congrArg (fun x => exteriorPower.ιMulti K n (Function.update (f ∘ v) i x))
    (LinearMap.congr_fun h (v i))

end Exterior

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "V" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "W" n => (⋀[K]^n (nNeg H Δ))
local notation "A" n => (⋀[K]^n L)
local notation "j" => LieSubalgebra.incl (nNeg H Δ)

/-- The adjoint Cartan operator on the negative Lie subalgebra. -/
def nilradicalOperator (h : H) : Module.End K (nNeg H Δ) :=
  LieModule.toEnd K H (generatorBasis H Δ).borelLower h

@[simp] theorem nilradicalOperator_apply (h : H) (x : nNeg H Δ) :
    (nilradicalOperator H Δ h x : L) = ⁅(h : L),(x : L)⁆ := rfl

/-- The Cartan action on the negative free chains is the tensor sum of the two actions. -/
def operator (n : ℕ) (h : H) : Module.End K (V ⊗[K] (W n)) :=
  TensorProduct.map (Enveloping.NegativeCartan.operator H Δ h) LinearMap.id +
    TensorProduct.map LinearMap.id (ExteriorPowerAction.induced n (nilradicalOperator H Δ h))

/-- The left Lie action minus the existing right Cartan operator is the ambient diagonal action. -/
def ambientOperator (n : ℕ) (h : H) : Module.End K (U ⊗[K] (A n)) :=
  restrictEnveloping (k := K) (h : L) - freeCartanQ n (h : L)

private theorem exterior_operator_ambient (n : ℕ) (h : H) (w : W n) :
    exteriorPower.map n (j).toLinearMap (ExteriorPowerAction.induced n (nilradicalOperator H Δ h) w) =
      ⁅(h : L), exteriorPower.map n (j).toLinearMap w⁆ := by
  have he : (j).toLinearMap.comp (nilradicalOperator H Δ h) =
      (LieModule.toEnd K L L (h : L)).comp (j).toLinearMap := by
    apply LinearMap.ext
    intro x
    exact nilradicalOperator_apply H Δ h x
  exact LinearMap.congr_fun (exterior_induced_natural n (j).toLinearMap _ _ he) w

/-- The actual negative chain inclusion intertwines the Cartan action. -/
theorem operator_ambient (n : ℕ) (h : H) (z : V ⊗[K] (W n)) :
    freeChainMap (j) n (operator H Δ n h z) =
      ambientOperator H n h (freeChainMap (j) n z) := by
  have hmap : (freeChainMap (j) n).comp (operator H Δ n h) =
      (ambientOperator H n h).comp (freeChainMap (j) n) := by
    apply TensorProduct.ext'
    intro u w
    simp only [LinearMap.comp_apply, operator, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, map_add, freeChainMap_tmul, Enveloping.NegativeCartan.inclusion_operator,
      exterior_operator_ambient, ambientOperator, LinearMap.sub_apply, restrictEnveloping_apply,
      freeCartanQ_tmul, TensorProduct.smul_tmul', smul_eq_mul, Ring.lie_def,
      TensorProduct.sub_tmul]
    abel
  exact LinearMap.congr_fun hmap z

/-- In each degree, the inclusion into the ambient free complex is injective. -/
theorem freeChainMap_injective (n : ℕ) : Function.Injective (freeChainMap (j) n) :=
  TensorProduct.map_injective_of_flat_flat _ _ (Enveloping.NegativeCartan.inclusion_injective H Δ)
    (exteriorPower.map_injective_field (fun _ _ h => Subtype.ext h))

private theorem ambientOperator_boundary (n : ℕ) (h : H) (z : U ⊗[K] (A (n+1))) :
    freeComplexD n (ambientOperator H (n+1) h z) = ambientOperator H n h (freeComplexD n z) := by
  have he : freeComplexD n (UniversalEnvelopingAlgebra.ι K (h : L) • z) =
      UniversalEnvelopingAlgebra.ι K (h : L) • freeComplexD n z := by
    rw [← freeBoundaryU_restrictScalars]
    exact (freeBoundaryU n).map_smul _ _
  simp only [ambientOperator, LinearMap.sub_apply, restrictEnveloping_apply, map_sub,
    he, freeComplex_commutes]

/-- Every actual negative free Chevalley–Eilenberg boundary commutes with the Cartan action. -/
theorem boundary_operator (n : ℕ) (h : H) (z : V ⊗[K] (W (n+1))) :
    freeComplexD n (operator H Δ (n+1) h z) = operator H Δ n h (freeComplexD n z) := by
  have natural (v : V ⊗[K] (W (n+1))) :
      freeChainMap (j) n (freeComplexD n v) = freeComplexD n (freeChainMap (j) (n+1) v) :=
    LinearMap.congr_fun (freeChainMap_boundary (j) n) v
  apply freeChainMap_injective H Δ n
  simp only [natural, operator_ambient, ambientOperator_boundary]

local instance envelopingLieRing : LieRingModule H V :=
  LieRingModule.compLieHom V (Enveloping.NegativeCartan.representation H Δ)

local instance envelopingLieModule : LieModule K H V :=
  LieModule.compLieHom V (Enveloping.NegativeCartan.representation H Δ)

local instance nilradicalLieRing : LieRingModule H (nNeg H Δ) :=
  inferInstanceAs (LieRingModule H (generatorBasis H Δ).borelLower)

local instance nilradicalLieModule : LieModule K H (nNeg H Δ) :=
  inferInstanceAs (LieModule K H (generatorBasis H Δ).borelLower)

/-- The tensor product Cartan representation gives exactly the constructed chain operator. -/
theorem operator_eq_lie (n : ℕ) (h : H) :
    operator H Δ n h = LieModule.toEnd K H (V ⊗[K] (W n)) h := by
  apply TensorProduct.ext'
  intro u w
  rw [LieModule.toEnd_apply_apply, TensorProduct.LieModule.lie_tmul_right]
  simp only [operator, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply] <;> rfl

/-- The negative enveloping algebra has its actual PBW weight decomposition. -/
theorem enveloping_weightSemisimple : WeightSemisimple K H V :=
  weightSemisimple_of_basis (Enveloping.NegativeCartan.rootPBWBasis H Δ)
    (fun w => negativeWordWeight H Δ w.val) (fun w h => Enveloping.NegativeCartan.operator_basis H Δ h w)

/-- The wedge of the negative nilradical has the ordinary exterior weight decomposition. -/
theorem exterior_weightSemisimple (n : ℕ) : WeightSemisimple K H (W n) := by
  classical
  let b := negativeRootBasis H Δ
  let χ : Set.powersetCard (Fin (Module.finrank K (nNeg H Δ))) n → H →ₗ[K] K :=
    fun s => ∑ i : Fin n, negativeRootWeight H Δ (Set.powersetCard.ofFinEmbEquiv.symm s i)
  apply weightSemisimple_of_basis (b.exteriorPower n) χ
  intro s h
  have hb (i : Fin (Module.finrank K (nNeg H Δ))) :
      ⁅h, b i⁆ = negativeRootWeight H Δ i h • b i :=
    Subtype.ext (lie_negativeRootBasis H Δ h i)
  simpa only [χ, LinearMap.sum_apply] using
    ExteriorPowerAction.lie_exteriorBasis b n h (fun i => negativeRootWeight H Δ i h) hb s

/-- Every negative free chain term decomposes into ordinary Cartan weights. -/
theorem chain_weightSemisimple (n : ℕ) : WeightSemisimple K H (V ⊗[K] (W n)) :=
  (enveloping_weightSemisimple H Δ).tensor (exterior_weightSemisimple H Δ n)

/-- Equivariance of the differential for the actual tensor product representation. -/
theorem boundary_lie (n : ℕ) (h : H) (z : V ⊗[K] (W (n+1))) :
    freeComplexD n ⁅h, z⁆ = ⁅h, freeComplexD n z⁆ := by
  simpa only [operator_eq_lie, LieModule.toEnd_apply_apply] using boundary_operator H Δ n h z

/-- The Cartan derivation on a negative Lie generator is the adjoint Cartan bracket. -/
theorem enveloping_operator_iota (h : H) (x : nNeg H Δ) :
    Enveloping.NegativeCartan.operator H Δ h (UniversalEnvelopingAlgebra.ι K x) =
      UniversalEnvelopingAlgebra.ι K (nilradicalOperator H Δ h x) := by
  apply Enveloping.NegativeCartan.inclusion_injective H Δ
  rw [Enveloping.NegativeCartan.inclusion_operator, PBW.envelopingMap_iota, PBW.envelopingMap_iota,
    ← (UniversalEnvelopingAlgebra.ι K).map_lie]
  rfl

/-- The chain Cartan action is compatible with the enveloping action by the derivation rule. -/
theorem operator_smul (n : ℕ) (h : H) (a : V) (z : V ⊗[K] (W n)) :
    operator H Δ n h (a • z) = Enveloping.NegativeCartan.operator H Δ h a • z +
      a • operator H Δ n h z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero, add_zero]
  | add x y hx hy =>
    simp only [smul_add, map_add, hx, hy]
    abel
  | tmul u w =>
    simp only [operator, TensorProduct.smul_tmul', smul_eq_mul, LinearMap.add_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, Enveloping.NegativeCartan.operator_mul,
      TensorProduct.add_tmul, smul_add]
    abel

/-- A negative root generator shifts each genuine free-chain weight by its root weight. -/
theorem generator_shifts (n : ℕ) (i : Fin (Module.finrank K (nNeg H Δ))) :
    WeightHomogeneous.Shifts (negativeRootWeight H Δ i)
      (EnvelopingHomogeneous.generator (V ⊗[K] (W n)) (negativeRootBasis H Δ i)) := by
  intro χ v
  rw [LieModule.mem_weightSpace]
  intro h
  let x := negativeRootBasis H Δ i
  have hx : nilradicalOperator H Δ h x = negativeRootWeight H Δ i h • x :=
    Subtype.ext (lie_negativeRootBasis H Δ h i)
  have hv : operator H Δ n h (v : V ⊗[K] (W n)) = χ h • (v : V ⊗[K] (W n)) := by
    rw [operator_eq_lie]
    exact (LieModule.mem_weightSpace χ v.val).mp v.property h
  change ⁅h, UniversalEnvelopingAlgebra.ι K x • (v : V ⊗[K] (W n))⁆ =
    (negativeRootWeight H Δ i + χ) h • (UniversalEnvelopingAlgebra.ι K x • (v : V ⊗[K] (W n)))
  change (LieModule.toEnd K H (V ⊗[K] (W n)) h) _ = _
  rw [← operator_eq_lie, operator_smul, enveloping_operator_iota, hx, map_smul, smul_assoc, hv]
  rw [smul_comm (UniversalEnvelopingAlgebra.ι K x), LinearMap.add_apply, add_smul]

end BGG.CENegativeCartan
