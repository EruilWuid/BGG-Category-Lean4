import BGG.Enveloping.WeightedComplex
import BGG.Verma.BottNegativeResolution

/-! Compatible Cartan weights after restriction from the full enveloping algebra to the negative part. -/

noncomputable section

namespace BGG.NegativeRestrictionWeights

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "V" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "F" => Verma.BottNegativeResolution.restrictNegative H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance ambientLieRing (X : ModuleCat.{u} U) : LieRingModule L X :=
  lieRingModuleOfEnveloping (k := K) (g := L)

local instance ambientLieModule (X : ModuleCat.{u} U) : LieModule K L X :=
  lieModuleOfEnveloping (k := K) (g := L)

/-- The two restrictions of the field action on an ambient module are canonically equivalent. -/
def scalarEquiv (X : ModuleCat.{u} U) : (F).obj X ≃ₗ[K] X where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    let m : X := x
    change PBW.envelopingMap (nNeg H Δ).incl (algebraMap K V r) • m = algebraMap K U r • m
    rw [AlgHom.commutes]

local instance restrictedLieRing (X : ModuleCat.{u} U) : LieRingModule H ((F).obj X) := by
  change LieRingModule H X
  infer_instance

local instance restrictedLieModule (X : ModuleCat.{u} U) : LieModule K H ((F).obj X) where
  smul_lie c h x := by
    apply (scalarEquiv H Δ X).injective
    change ⁅c • h, scalarEquiv H Δ X x⁆ = scalarEquiv H Δ X (c • ⁅h,x⁆)
    rw [map_smul]
    exact smul_lie c h _
  lie_smul c h x := by
    apply (scalarEquiv H Δ X).injective
    change ⁅h, scalarEquiv H Δ X (c • x)⁆ = scalarEquiv H Δ X (c • ⁅h,x⁆)
    simp only [map_smul, lie_smul] <;> rfl

/-- Negative restriction inherits ordinary weights and the actual root shifts from the ambient action. -/
def term (X : ModuleCat.{u} U) (hX : WeightSemisimple K H X) :
    EnvelopingWeightedComplex.Term (negativeRootBasis H Δ) (negativeRootWeight H Δ) ((F).obj X) where
  lieRing := restrictedLieRing H Δ X
  lie := restrictedLieModule H Δ X
  semisimple := by
    let f : X →ₗ⁅K,H⁆ (F).obj X :=
      { __ := (scalarEquiv H Δ X).symm.toLinearMap
        map_lie' {_ _} := rfl }
    exact hX.of_surjective f (scalarEquiv H Δ X).symm.surjective
  shifts i := by
    intro χ v
    rw [LieModule.mem_weightSpace]
    intro h
    let x : L := (negativeRootBasis H Δ i : nNeg H Δ)
    let m : X := scalarEquiv H Δ X v.val
    have hv := congrArg (scalarEquiv H Δ X) ((LieModule.mem_weightSpace χ v.val).mp v.property h)
    rw [map_smul] at hv
    change UniversalEnvelopingAlgebra.ι K (h : L) • m = χ h • m at hv
    have hr : ⁅UniversalEnvelopingAlgebra.ι K (h : L), UniversalEnvelopingAlgebra.ι K x⁆ =
        negativeRootWeight H Δ i h • UniversalEnvelopingAlgebra.ι K x := by
      rw [← (UniversalEnvelopingAlgebra.ι K).map_lie]
      change UniversalEnvelopingAlgebra.ι K ⁅(h : L), (negativeRootBasis H Δ i : L)⁆ = _
      rw [lie_negativeRootBasis, map_smul]
    rw [Ring.lie_def, sub_eq_iff_eq_add] at hr
    apply (scalarEquiv H Δ X).injective
    rw [map_smul]
    change UniversalEnvelopingAlgebra.ι K (h : L) •
        (PBW.envelopingMap (nNeg H Δ).incl (UniversalEnvelopingAlgebra.ι K (negativeRootBasis H Δ i)) • m) =
      (negativeRootWeight H Δ i + χ) h •
        (PBW.envelopingMap (nNeg H Δ).incl (UniversalEnvelopingAlgebra.ι K (negativeRootBasis H Δ i)) • m)
    rw [PBW.envelopingMap_iota]
    change UniversalEnvelopingAlgebra.ι K (h : L) • (UniversalEnvelopingAlgebra.ι K x • m) =
      (negativeRootWeight H Δ i + χ) h • (UniversalEnvelopingAlgebra.ι K x • m)
    rw [← mul_smul, hr, add_smul, smul_assoc, mul_smul, hv, smul_comm (UniversalEnvelopingAlgebra.ι K x),
      LinearMap.add_apply, add_smul]

/-- Restricting any ambient enveloping morphism gives a weight-preserving morphism. -/
theorem preserves {X Y : ModuleCat.{u} U} (hX : WeightSemisimple K H X) (hY : WeightSemisimple K H Y)
    (f : X ⟶ Y) : EnvelopingWeightedComplex.Preserves (term H Δ X hX) (term H Δ Y hY) ((F).map f) := by
  apply EnvelopingWeightedComplex.preserves_of_lie
  intro h x
  exact f.hom.map_smul (UniversalEnvelopingAlgebra.ι K (h : L)) x

end BGG.NegativeRestrictionWeights
