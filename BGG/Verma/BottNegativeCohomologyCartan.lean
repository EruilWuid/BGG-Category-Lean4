import BGG.Verma.BottNegativeCochainCartan
import BGG.Verma.BottCartanAction

/-! The ordinary negative cohomology quotient has the Cartan eigenvalues from the BGG resolution. -/

noncomputable section

namespace BGG.Verma.BottNegativeCohomologyCartan

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular CEFreeCohomology
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] CEAugmentation.freeTrivialModule
attribute [-instance] ModuleCat.Hom.instModule ModuleCat.instSMulHom

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)

local notation "V" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "X" => (Functor.obj (BottNegativeResolution.restrictNegative H Δ)
  (ObjectProperty.FullSubcategory.obj (BottNegativeWeights.endpoint H Δ lam)) : ModuleCat V)
local notation "T" => ModuleCat.of V K
local notation "D" => EnvelopingTensorCohomology.Coefficient (K := K) (L := nNeg H Δ) X
local notation "P" => BottNegativeExt.resolution H Δ lam hlam
local notation "cmp" => BottWeightedComparison.comparison H Δ lam hlam
local notation "pw" => BottNegativeWeights.weights H Δ lam hlam
local notation "qw" => BottWeightedComparison.tensorWeights H Δ lam
local notation "coeq" => EnvelopingTensorCochains.cochainEquiv (K := K) (L := nNeg H Δ) X
local notation "trivial" => EnvelopingTrivialHom.iota_trivial (K := K) (L := nNeg H Δ)
local notation "Coh" n => (EnvelopingTensorCohomology.DualCohomology (K := K) (L := nNeg H Δ) X n)
local notation "Z" n => (cocycles (K := K) (L := nNeg H Δ) (M := D) n)

set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

/-- The ordinary Cartan operator carries closed cochains to closed cochains. -/
def cocycleOperator (n : ℕ) (h : H) : Module.End K (Z n) :=
  ((BottNegativeCochainCartan.operator H Δ lam n h).comp (Z n).subtype).codRestrict _ (fun f => by
    change CEFreeCochains.differential n (BottNegativeCochainCartan.operator H Δ lam n h f.val) = 0
    rw [BottNegativeCochainCartan.differential_operator, show CEFreeCochains.differential n f.val = 0 from f.property,
      map_zero])

/-- The Cartan operator on the ordinary cohomology quotient, independent of the representative. -/
def classOperator (n : ℕ) (h : H) : Module.End K (Coh n) :=
  (boundaries n).mapQ (boundaries n) (cocycleOperator H Δ lam n h) (by
    intro f hf
    cases n with
    | zero =>
      have hzero : f = 0 := by simpa only [boundaries, Submodule.mem_bot] using hf
      change cocycleOperator H Δ lam 0 h f ∈ (⊥ : Submodule K (Z 0))
      simp only [hzero, map_zero, Submodule.mem_bot]
    | succ n =>
      obtain ⟨g, hg⟩ := hf
      refine ⟨BottNegativeCochainCartan.operator H Δ lam n h g, Subtype.ext ?_⟩
      change CEFreeCochains.differential n (BottNegativeCochainCartan.operator H Δ lam n h g) =
        BottNegativeCochainCartan.operator H Δ lam (n+1) h f.val
      rw [BottNegativeCochainCartan.differential_operator]
      exact congrArg (BottNegativeCochainCartan.operator H Δ lam (n+1) h)
        (congrArg (fun z : Z (n+1) => z.val) hg))

/-- Actual Cartan action on BGG maps into the trivial negative module. -/
def bggOperator (n : ℕ) (h : H) : Module.End K ((P).complex.X n ⟶ T) :=
  EnvelopingTrivialHom.operator ((pw).term n) (trivial) h

/-- The concrete map from BGG cochains to ordinary cohomology intertwines the Cartan operators. -/
theorem classMap_operator (n : ℕ) (h : H) (f : (P).complex.X n ⟶ T) :
    classOperator H Δ lam n h (BottWeightedCohomology.classMap H Δ lam hlam n f) =
      BottWeightedCohomology.classMap H Δ lam hlam n (bggOperator H Δ lam hlam n h f) := by
  change (boundaries n).mkQ
    (cocycleOperator H Δ lam n h (BottWeightedCohomology.representative H Δ lam hlam n f)) =
      (boundaries n).mkQ (BottWeightedCohomology.representative H Δ lam hlam n (bggOperator H Δ lam hlam n h f))
  apply congrArg (boundaries n).mkQ
  apply Subtype.ext
  change BottNegativeCochainCartan.operator H Δ lam n h ((coeq) n ((cmp).inv.f n ≫ f)) =
    (coeq) n ((cmp).inv.f n ≫ bggOperator H Δ lam hlam n h f)
  rw [BottNegativeCochainCartan.operator_apply_equiv]
  exact congrArg ((coeq) n) (EnvelopingTrivialHom.natural ((qw).term n) ((pw).term n) ((cmp).inv.f n)
    (BottWeightedComparison.comparison_inv_preserves H Δ lam hlam n) (trivial) h f)

/-- The genuine BGG Cartan operator in its Weyl layer coordinates. -/
theorem homCoordinates_operator (n : ℕ) (h : H) (f : (P).complex.X n ⟶ T)
    (w : WeakBGGCanonicalBiproduct.Layer H Δ n) :
    BottNegativeExt.homCoordinates H Δ lam hlam n (bggOperator H Δ lam hlam n h f) w =
      -(Center.dotAction H Δ w.val.val lam h) * BottNegativeExt.homCoordinates H Δ lam hlam n f w := by
  have hr : (bggOperator H Δ lam hlam n h f).hom = BottCartanAction.act H Δ lam n h f.hom := by
    apply LinearMap.ext
    intro v
    change (EnvelopingTrivialHom.onMorphism ((pw).term n) (trivial) h f).hom v =
      BottCartanAction.act H Δ lam n h f.hom v
    rw [EnvelopingTrivialHom.onMorphism_apply, BottCartanAction.precomposition_identity]
    <;> rfl
  change BottNegativeHom.coordinates H Δ lam n (bggOperator H Δ lam hlam n h f).hom w =
    -(Center.dotAction H Δ w.val.val lam h) * BottNegativeHom.coordinates H Δ lam n f.hom w
  rw [hr]
  exact BottCartanAction.coordinate_act H Δ lam n h f.hom w

/-- Coordinates on the actual ordinary cohomology followed through the weighted comparison. -/
def coordinates (n : ℕ) : (Coh n) ≃ₗ[K] (WeakBGGCanonicalBiproduct.Layer H Δ n → K) :=
  (BottWeightedCohomology.cohomologyEquiv H Δ lam hlam n).symm.trans
    (BottNegativeExt.homCoordinates H Δ lam hlam n)

/-- In ordinary negative cohomology the coordinate of a Weyl label has the negative dot weight. -/
theorem coordinate_operator (n : ℕ) (h : H) (c : Coh n)
    (w : WeakBGGCanonicalBiproduct.Layer H Δ n) :
    coordinates H Δ lam hlam n (classOperator H Δ lam n h c) w =
      -(Center.dotAction H Δ w.val.val lam h) * coordinates H Δ lam hlam n c w := by
  let e := BottWeightedCohomology.cohomologyEquiv H Δ lam hlam n
  obtain ⟨f,rfl⟩ := e.surjective c
  change coordinates H Δ lam hlam n (classOperator H Δ lam n h (BottWeightedCohomology.classMap H Δ lam hlam n f)) w = _
  rw [classMap_operator]
  change BottNegativeExt.homCoordinates H Δ lam hlam n (e.symm (e (bggOperator H Δ lam hlam n h f))) w =
    -(Center.dotAction H Δ w.val.val lam h) * BottNegativeExt.homCoordinates H Δ lam hlam n (e.symm (e f)) w
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact homCoordinates_operator H Δ lam hlam n h f w

include hlam in
/-- The actual Cartan action on ordinary negative cohomology is a Lie representation. -/
def representation (n : ℕ) : H →ₗ⁅K⁆ Module.End K (Coh n) where
  toFun := classOperator H Δ lam n
  map_add' h k := by
    apply LinearMap.ext
    intro c
    apply (coordinates H Δ lam hlam n).injective
    funext w
    simp [coordinate_operator, map_add, neg_add, mul_add, add_mul] <;> ring
  map_smul' r h := by
    apply LinearMap.ext
    intro c
    apply (coordinates H Δ lam hlam n).injective
    funext w
    simp [coordinate_operator, map_smul, smul_eq_mul, mul_assoc] <;> ring
  map_lie' := by
    intro h k
    letI := (generatorBasis H Δ).isLieAbelian_cartan
    rw [trivial_lie_zero H H, Ring.lie_def]
    apply LinearMap.ext
    intro c
    apply (coordinates H Δ lam hlam n).injective
    funext w
    simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub, Pi.sub_apply,
      coordinate_operator, map_zero, neg_zero, zero_mul]
    ring

end BGG.Verma.BottNegativeCohomologyCartan

attribute [instance] ModuleCat.Hom.instModule ModuleCat.instSMulHom
