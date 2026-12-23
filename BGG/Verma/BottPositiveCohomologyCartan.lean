import BGG.Verma.BottPositiveCochainCartan
import BGG.Verma.BottNegativeCohomologyCartan
import BGG.Lie.WeightBasisFiber
import BGG.Weight.DominantDotBruhat

/-! Bott's Cartan-weight computation for actual ordinary positive nilradical cohomology. -/

noncomputable section

namespace BGG.Verma.BottPositiveCohomologyCartan

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular CEFreeCohomology CEFreeCochains
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)

local notation "V" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "X₋" => (Functor.obj (BottNegativeResolution.restrictNegative H Δ)
  (ObjectProperty.FullSubcategory.obj (BottNegativeWeights.endpoint H Δ lam)) : ModuleCat V)
local notation "D" => EnvelopingTensorCohomology.Coefficient (K := K) (L := nNeg H Δ) X₋
local notation "X₊" => BottPositiveCohomology.positiveModule H Δ lam
local notation "Coh₊" n => BottPositiveCohomology.PositiveCohomology H Δ lam n
local notation "Z₊" n => (cocycles (K := K) (L := nPos H Δ) (M := X₊) n)
local notation "Z₋" n => (cocycles (K := K) (L := nNeg H Δ) (M := D) n)
local notation "posOp" => BottPositiveCochainCartan.operator H Δ lam
local notation "negOp" => BottNegativeCochainCartan.operator H Δ lam
local notation "pullback" => BottPositiveCochainCartan.pullback H Δ lam hlam
local notation "transfer" => BottPositiveCohomology.cohomologyEquiv H Δ lam hlam

set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

/-- The positive Cartan operator, calculated by the signed Chevalley cohomology comparison. -/
def classOperator (n : ℕ) (h : H) : Module.End K (Coh₊ n) :=
  ((transfer) n).toLinearMap.comp
    ((-BottNegativeCohomologyCartan.classOperator H Δ lam n h).comp ((transfer) n).symm.toLinearMap)

include hlam in
/-- The usual positive cochain action sends closed cochains to closed cochains. -/
theorem operator_closed (n : ℕ) (h : H) (f : Z₊ n) : (posOp) n h f.val ∈ Z₊ n := by
  change differential n ((posOp) n h f.val) = 0
  rw [BottPositiveCochainCartan.differential_operator H Δ lam hlam,
    show differential n f.val = 0 from f.property, map_zero]

/-- The transported operator is exactly the one induced by the ordinary positive cochain action. -/
theorem classOperator_mkQ (n : ℕ) (h : H) (f : Z₊ n) :
    classOperator H Δ lam hlam n h ((boundaries n).mkQ f) =
      (boundaries n).mkQ ⟨(posOp) n h f.val, operator_closed H Δ lam hlam n h f⟩ := by
  obtain ⟨g, hg⟩ := ((pullback) n).surjective f.val
  have hz : g ∈ Z₋ n := by
    change differential n g = 0
    apply ((pullback) (n+1)).injective
    rw [← BottPositiveCochainCartan.differential_pullback H Δ lam hlam, hg, map_zero]
    exact f.property
  let s : Z₋ n := ⟨g,hz⟩
  have hclosed : (pullback) n g ∈ Z₊ n := by rw [hg]; exact f.property
  have hf : (transfer) n ((boundaries n).mkQ s) = (boundaries n).mkQ f := by
    rw [BottPositiveCohomology.cohomologyEquiv_mkQ H Δ lam hlam n g hz hclosed]
    exact congrArg (boundaries n).mkQ (Subtype.ext hg)
  rw [← hf]
  change (transfer) n (-(BottNegativeCohomologyCartan.classOperator H Δ lam n h)
    (((transfer) n).symm ((transfer) n ((boundaries n).mkQ s)))) = _
  rw [LinearEquiv.symm_apply_apply]
  let s' : Z₋ n := -(BottNegativeCohomologyCartan.cocycleOperator H Δ lam n h s)
  have hs' : (pullback) n s'.val = (posOp) n h f.val := by
    change (pullback) n (-((negOp) n h g)) = (posOp) n h f.val
    rw [map_neg, ← BottPositiveCochainCartan.operator_pullback H Δ lam hlam, hg]
  have hz' : (pullback) n s'.val ∈ Z₊ n := by
    rw [hs']
    exact operator_closed H Δ lam hlam n h f
  have he :
      -(BottNegativeCohomologyCartan.classOperator H Δ lam n h) ((boundaries n).mkQ s) =
        (boundaries n).mkQ s' := by
    let c := BottNegativeCohomologyCartan.cocycleOperator H Δ lam n h s
    change -((boundaries n).mkQ c) = (boundaries n).mkQ (-c)
    rw [map_neg]
  calc
    _ = (transfer) n ((boundaries n).mkQ s') := congrArg ((transfer) n) he
    _ = _ := (BottPositiveCohomology.cohomologyEquiv_mkQ H Δ lam hlam n s'.val s'.property hz').trans (by
      apply congrArg (boundaries n).mkQ
      apply Subtype.ext
      change (pullback) n s'.val = (posOp) n h f.val
      exact hs')

/-- Weyl-layer coordinates on the positive ordinary cohomology, with the ordinary Cartan action. -/
def coordinates (n : ℕ) : (Coh₊ n) ≃ₗ[K] (WeakBGGCanonicalBiproduct.Layer H Δ n → K) :=
  ((transfer) n).symm.trans (BottNegativeCohomologyCartan.coordinates H Δ lam hlam n)

/-- Humphreys 6.6: in positive ordinary cohomology the coordinate at w has weight w dot lambda. -/
theorem coordinate_operator (n : ℕ) (h : H) (f : Coh₊ n)
    (w : WeakBGGCanonicalBiproduct.Layer H Δ n) :
    coordinates H Δ lam hlam n (classOperator H Δ lam hlam n h f) w =
      Center.dotAction H Δ w.val.val lam h * coordinates H Δ lam hlam n f w := by
  let e := (transfer) n
  let a := BottNegativeCohomologyCartan.coordinates H Δ lam hlam n
  change a (e.symm (e (-(BottNegativeCohomologyCartan.classOperator H Δ lam n h (e.symm f))))) w =
    Center.dotAction H Δ w.val.val lam h * a (e.symm f) w
  rw [LinearEquiv.symm_apply_apply, map_neg]
  change -a (BottNegativeCohomologyCartan.classOperator H Δ lam n h (e.symm f)) w =
    Center.dotAction H Δ w.val.val lam h * a (e.symm f) w
  rw [BottNegativeCohomologyCartan.coordinate_operator, neg_mul, neg_neg]

/-- The ordinary positive Cartan action is a Lie representation on cohomology. -/
def representation (n : ℕ) : H →ₗ⁅K⁆ Module.End K (Coh₊ n) where
  toFun := classOperator H Δ lam hlam n
  map_add' h k := by
    apply LinearMap.ext
    intro f
    apply (coordinates H Δ lam hlam n).injective
    funext w
    simp [coordinate_operator, map_add, mul_add, add_mul]
  map_smul' r h := by
    apply LinearMap.ext
    intro f
    apply (coordinates H Δ lam hlam n).injective
    funext w
    simp [coordinate_operator, map_smul, smul_eq_mul, mul_assoc]
  map_lie' := by
    intro h k
    letI := (generatorBasis H Δ).isLieAbelian_cartan
    rw [trivial_lie_zero H H, Ring.lie_def]
    apply LinearMap.ext
    intro f
    apply (coordinates H Δ lam hlam n).injective
    funext w
    simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub, Pi.sub_apply,
      coordinate_operator, map_zero, zero_mul]
    ring

/-- The Cartan Lie ring action coming from the actual cohomology representation. -/
def cohomologyLieRing (n : ℕ) : LieRingModule H (Coh₊ n) :=
  LieRingModule.compLieHom _ (representation H Δ lam hlam n)

/-- The field-linear Lie module structure on the ordinary cohomology. -/
def cohomologyLieModule (n : ℕ) :
    letI := cohomologyLieRing H Δ lam hlam n
    LieModule K H (Coh₊ n) :=
  LieModule.compLieHom _ (representation H Δ lam hlam n)

/-- The Weyl coordinate vectors give a basis on the ordinary cohomology quotient. -/
def eigenbasis (n : ℕ) : Module.Basis (WeakBGGCanonicalBiproduct.Layer H Δ n) K (Coh₊ n) := by
  classical
  letI := Fintype.ofFinite (WeakBGGCanonicalBiproduct.Layer H Δ n)
  exact (Pi.basisFun K _).map (coordinates H Δ lam hlam n).symm

/-- Each vector of the basis is an eigenvector for its specified Weyl dot weight. -/
theorem eigenbasis_lie (n : ℕ) (h : H) (w : WeakBGGCanonicalBiproduct.Layer H Δ n) :
    letI := cohomologyLieRing H Δ lam hlam n
    ⁅h, eigenbasis H Δ lam hlam n w⁆ =
      Center.dotAction H Δ w.val.val lam h • eigenbasis H Δ lam hlam n w := by
  classical
  change classOperator H Δ lam hlam n h (eigenbasis H Δ lam hlam n w) = _
  apply (coordinates H Δ lam hlam n).injective
  funext v
  rw [coordinate_operator, map_smul]
  have he : coordinates H Δ lam hlam n (eigenbasis H Δ lam hlam n w) = Pi.single w 1 := by
    simp [eigenbasis, Module.Basis.map_apply]
  rw [he]
  by_cases hv : v = w
  · subst v
    simp [smul_eq_mul]
  · simp [Pi.single_eq_of_ne hv, smul_eq_mul]

/-- The ordinary cohomology is the direct sum of its genuine Cartan weight spaces. -/
theorem weightSemisimple (n : ℕ) :
    letI := cohomologyLieRing H Δ lam hlam n
    letI := cohomologyLieModule H Δ lam hlam n
    WeightSemisimple K H (Coh₊ n) := by
  letI := cohomologyLieRing H Δ lam hlam n
  letI := cohomologyLieModule H Δ lam hlam n
  exact weightSemisimple_of_basis (eigenbasis H Δ lam hlam n)
    (fun w => Center.dotAction H Δ w.val.val lam) (fun w h => eigenbasis_lie H Δ lam hlam n h w)

/-- Actual weight-space dimensions count the matching length-layer labels. -/
theorem finrank_weightSpace (n : ℕ) (μ : H →ₗ[K] K) :
    letI := cohomologyLieRing H Δ lam hlam n
    letI := cohomologyLieModule H Δ lam hlam n
    Module.finrank K (LieModule.weightSpace (Coh₊ n) μ) =
      Nat.card {w : WeakBGGCanonicalBiproduct.Layer H Δ n // Center.dotAction H Δ w.val.val lam = μ} := by
  classical
  letI := cohomologyLieRing H Δ lam hlam n
  letI := cohomologyLieModule H Δ lam hlam n
  letI := Fintype.ofFinite (WeakBGGCanonicalBiproduct.Layer H Δ n)
  let χ := fun w : WeakBGGCanonicalBiproduct.Layer H Δ n => Center.dotAction H Δ w.val.val lam
  let e : {w // (χ w : H → K) = (μ : H → K)} ≃ {w // χ w = μ} :=
    { toFun := fun w => ⟨w.val, LinearMap.ext fun x => congrFun w.property x⟩
      invFun := fun w => ⟨w.val, congrArg (fun f : H →ₗ[K] K => (f : H → K)) w.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  have h := Lie.WeightBasisFiber.finrank_weightSpace (eigenbasis H Δ lam hlam n)
    (fun w => (χ w : H → K)) (fun h w => eigenbasis_lie H Δ lam hlam n h w) (μ : H → K)
  exact h.trans (Nat.card_eq_fintype_card.symm.trans (Nat.card_congr e))

/-- The stated Weyl dot weights have one-dimensional actual cohomology weight spaces. -/
theorem finrank_weightSpace_label (n : ℕ) (w : WeakBGGCanonicalBiproduct.Layer H Δ n) :
    letI := cohomologyLieRing H Δ lam hlam n
    letI := cohomologyLieModule H Δ lam hlam n
    Module.finrank K (LieModule.weightSpace (Coh₊ n) (Center.dotAction H Δ w.val.val lam)) = 1 := by
  rw [finrank_weightSpace H Δ lam hlam]
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨w,rfl⟩, fun v => ?_⟩
  exact Subtype.ext (Subtype.ext (Weight.dominant_weylDot_injective H Δ hlam v.property))

end BGG.Verma.BottPositiveCohomologyCartan
