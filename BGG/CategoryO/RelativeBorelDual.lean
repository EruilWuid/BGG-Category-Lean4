import BGG.CategoryO.RelativeBorelRestriction
import BGG.CategoryO.PositiveInjectiveAcyclic
import BGG.Weight.SelectedWeightComponents

/-! Full and restricted transpose-dual Verma modules over the actual upper Borel. -/

noncomputable section

namespace BGG.RelativeBorelDual

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular RelativeBorel Opposite
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Verma.lieRingModule Verma.lieModule
attribute [local instance] Verma.DualCochainCoefficients.transposeRing
  Verma.DualCochainCoefficients.transposeLie

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Uᵇ" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "U₊" => UniversalEnvelopingAlgebra K (nPos H Δ)
local notation "W" => RelativeWeightModules.Category K (bPos H Δ) (cartan H Δ)
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "V" => Verma.Space H Δ μ
local notation "D" => Module.Dual K V
local notation "Q" => Verma.DualCochainCoefficients.Restricted H Δ μ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- The full transpose-dual Verma as an actual ambient enveloping module. -/
def ambientFull : ModuleCat.{u} U := by
  letI : Module U D := (τ).dualEnvelopingModule
  exact ModuleCat.of U D

/-- Its restriction to the Borel, with no weight-finiteness condition on the full dual. -/
abbrev full : ModuleCat.{u} Uᵇ := (restriction H Δ).obj (ambientFull H Δ μ)

/-- The actual restricted dual Verma as a relative Borel object. -/
abbrev restricted : W :=
  (fromO H Δ).obj ((CategoryODuality.functor H Δ (τ)
    (Chevalley.rootAntiInvolution_cartan H Δ)).obj (op (NativeVermaExtensions.vermaObj H Δ μ)))

/-- Identify the bundled full coefficient with its original field dual. -/
def fullScalars : full H Δ μ ≃ₗ[K] D where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r a := by
    letI : Module U D := (τ).dualEnvelopingModule
    letI : IsScalarTower K U D := envelopingModule_isScalarTower (LieModule.toEnd K L D)
    let f : D := a
    change PBW.envelopingMap (bPos H Δ).incl (algebraMap K Uᵇ r) • f = r • f
    rw [AlgHom.commutes,algebraMap_smul]

/-- Identify the bundled restricted coefficient with its original vector space. -/
def restrictedScalars : (restricted H Δ μ).obj ≃ₗ[K] Q where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r a := by
    letI : Module U Q := (τ).weightDualEnvelopingModule H (adjoint_weightSemisimple H)
    letI : IsScalarTower K U Q := envelopingModule_isScalarTower (LieModule.toEnd K L Q)
    let f : Q := a
    change PBW.envelopingMap (bPos H Δ).incl (algebraMap K Uᵇ r) • f = r • f
    rw [AlgHom.commutes,algebraMap_smul]

theorem fullScalars_iota (b : bPos H Δ) (a : full H Δ μ) :
    fullScalars H Δ μ (UniversalEnvelopingAlgebra.ι K b • a) =
      ⁅(b : L),fullScalars H Δ μ a⁆ := by
  letI : Module U D := (τ).dualEnvelopingModule
  let f : D := a
  change PBW.envelopingMap (bPos H Δ).incl (UniversalEnvelopingAlgebra.ι K b) • f = _
  rw [PBW.envelopingMap_iota]
  exact envelopingModule_ι_smul (LieModule.toEnd K L D) (b : L) f

theorem restrictedScalars_iota (b : bPos H Δ) (a : (restricted H Δ μ).obj) :
    restrictedScalars H Δ μ (UniversalEnvelopingAlgebra.ι K b • a) =
      ⁅(b : L),restrictedScalars H Δ μ a⁆ := by
  letI : Module U Q := (τ).weightDualEnvelopingModule H (adjoint_weightSemisimple H)
  let f : Q := a
  change PBW.envelopingMap (bPos H Δ).incl (UniversalEnvelopingAlgebra.ι K b) • f = _
  rw [PBW.envelopingMap_iota]
  exact envelopingModule_ι_smul (LieModule.toEnd K L Q) (b : L) f

/-- Forget finite support by an actual Borel-linear morphism. -/
def inclusion : (restricted H Δ μ).obj ⟶ full H Δ μ := by
  let e := fullScalars H Δ μ
  let r := restrictedScalars H Δ μ
  let f : (restricted H Δ μ).obj →ₗ[K] full H Δ μ :=
    e.symm.toLinearMap.comp ((Q).incl.toLinearMap.comp r.toLinearMap)
  let g := envelopingMapOfIota f (by
    intro b a
    apply e.injective
    have hv (x : (restricted H Δ μ).obj) : e (f x) = (r x).val := e.apply_symm_apply _
    rw [hv,fullScalars_iota,hv,restrictedScalars_iota]
    rfl)
  exact ModuleCat.ofHom (X := (restricted H Δ μ).obj) (Y := full H Δ μ) g

/-- Pull a Borel module back to its positive nilradical. -/
abbrev positiveRestriction : ModuleCat.{u} Uᵇ ⥤ ModuleCat.{u} U₊ :=
  ModuleCat.restrictScalars (PBW.envelopingMap (BorelFlag.positiveInclusion H Δ)).toRingHom

/-- Two successive positive restrictions give the direct inclusion on enveloping algebras. -/
theorem positive_comp :
    (PBW.envelopingMap (bPos H Δ).incl).comp (PBW.envelopingMap (BorelFlag.positiveInclusion H Δ)) =
      PBW.envelopingMap (nPos H Δ).incl := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change PBW.envelopingMap (bPos H Δ).incl
    (PBW.envelopingMap (BorelFlag.positiveInclusion H Δ) (UniversalEnvelopingAlgebra.ι K x)) =
    PBW.envelopingMap (nPos H Δ).incl (UniversalEnvelopingAlgebra.ι K x)
  rw [PBW.envelopingMap_iota,PBW.envelopingMap_iota,PBW.envelopingMap_iota]
  rfl

/-- The positive restriction of the full Borel dual is the injective full positive dual. -/
def positiveFullIso :
    (positiveRestriction H Δ).obj (full H Δ μ) ≅ Verma.FullDualCoinduced.positiveFullDual H Δ μ := by
  let e : (positiveRestriction H Δ).obj (full H Δ μ) ≃ₗ[U₊]
      Verma.FullDualCoinduced.positiveFullDual H Δ μ :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro a f
        letI : Module U D := (τ).dualEnvelopingModule
        let φ : D := f
        change PBW.envelopingMap (bPos H Δ).incl (PBW.envelopingMap (BorelFlag.positiveInclusion H Δ) a) • φ =
          PBW.envelopingMap (nPos H Δ).incl a • φ
        rw [← AlgHom.comp_apply,positive_comp] }
  exact e.toModuleIso

end BGG.RelativeBorelDual