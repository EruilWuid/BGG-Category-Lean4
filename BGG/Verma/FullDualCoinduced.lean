import BGG.Lie.ChevalleyNilradicalEnveloping
import BGG.Lie.CECoinduced
import BGG.Weight.RestrictedDualAction
import BGG.Verma.Hom

/-! The full transpose dual of an actual Verma is coinduced on the positive nilradical. -/

noncomputable section

namespace BGG.Verma.FullDualCoinduced

open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular
open MulOpposite BGG.Chevalley
open scoped ModuleCat.Algebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Verma.lieRingModule Verma.lieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
  (μ : H →ₗ[K] K)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "U₊" => UniversalEnvelopingAlgebra K (nPos H Δ)
local notation "U₋" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "V" => Verma.Space H Δ μ
local notation "τ" => rootAntiInvolution H Δ
local notation "D" => Module.Dual K V

set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false

/-- The full transpose dual restricted along the actual positive enveloping inclusion. -/
def positiveFullDual : ModuleCat.{u} U₊ := by
  letI : Module U D := (τ).dualEnvelopingModule
  exact (ModuleCat.restrictScalars (PBW.envelopingMap (nPos H Δ).incl).toRingHom).obj
    (ModuleCat.of U D)

/-- A positive enveloping element gives an actual Verma vector by transpose and negative PBW. -/
def regularVector : U₊ ≃ₗ[K] V :=
  (transposePositive H Δ).trans (Verma.pbwEquiv H Δ μ).symm

/-- Right multiplication before reaching the Verma acts by left transpose after reaching it. -/
theorem regularVector_mul (a b : U₊) :
    regularVector H Δ μ (a*b) =
      PBW.envelopingMap (nNeg H Δ).incl (transposePositive H Δ b) • regularVector H Δ μ a := by
  apply (Verma.pbwEquiv H Δ μ).injective
  rw [Verma.pbwEquiv_negative_smul]
  change (Verma.pbwEquiv H Δ μ) ((Verma.pbwEquiv H Δ μ).symm (transposePositive H Δ (a*b))) =
    transposePositive H Δ b *
      (Verma.pbwEquiv H Δ μ) ((Verma.pbwEquiv H Δ μ).symm (transposePositive H Δ a))
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,transposePositive_mul]

/-- The full dual action of any enveloping element is evaluation after its ambient transpose. -/
theorem full_smul_apply (a : U) (f : D) (v : V) :
    ((τ).dualEnvelopingModule (M := V)).smul a f v =
      f (unop ((τ).envelopingHom a) • v) := by
  letI : Module U D := (τ).dualEnvelopingModule
  change (a • f) v = f (unop ((τ).envelopingHom a) • v)
  induction a using BGG.enveloping_induction generalizing f v with
  | hscalar r =>
    letI := (τ).dualLieRingModule (M := V)
    letI := (τ).dualLieModule (M := V)
    letI : IsScalarTower K U D := envelopingModule_isScalarTower (LieModule.toEnd K L D)
    rw [algebraMap_smul,AlgHom.commutes]
    change r • f v = f (algebraMap K U r • v)
    rw [algebraMap_smul,map_smul]
  | hlie x =>
    change ((τ).dualEnvelopingModule (M := V)).smul (UniversalEnvelopingAlgebra.ι K x) f v = _
    rw [LieAntiInvolution.dualEnvelopingModule_ι,LieAntiInvolution.envelopingHom_ι,unop_op]
    rfl
  | hadd a b ha hb =>
    simp only [add_smul,LinearMap.add_apply,ha,hb,map_add]
    change f (unop ((τ).envelopingHom a) • v) + f (unop ((τ).envelopingHom b) • v) =
      f ((unop ((τ).envelopingHom a) + unop ((τ).envelopingHom b)) • v)
    rw [add_smul,map_add]
  | hmul a b ha hb =>
    rw [mul_smul,ha,hb,map_mul,unop_mul,mul_smul]

/-- The scalar restriction of the regular positive algebra gives its original field vector space. -/
private def regularScalars :
    (ModuleCat.restrictScalars (algebraMap K U₊)).obj (ModuleCat.of U₊ U₊) ≃ₗ[K] U₊ where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r a := by
    let a' : U₊ := a
    change algebraMap K U₊ r * a' = (r • a' : U₊)
    exact (Algebra.smul_def r a').symm

/-- The full transpose dual is the actual coinduced module, through evaluation of Verma vectors. -/
def coinducedEquiv : positiveFullDual H Δ μ ≃ₗ[U₊]
    CECoinduced.coefficient (nPos H Δ) (ModuleCat.of K K) := by
  let A := (ModuleCat.restrictScalars (algebraMap K U₊)).obj (ModuleCat.of U₊ U₊)
  let e := (regularScalars H Δ).trans (regularVector H Δ μ)
  let d := ModuleCat.CoextendScalars.equiv (algebraMap K U₊) (ModuleCat.of K K)
  let q : D ≃ₗ[K] (A →ₗ[K] K) :=
    LinearEquiv.arrowCongr e.symm (LinearEquiv.refl K K)
  refine
    { q.toAddEquiv.trans d.symm.toAddEquiv with
      map_smul' := ?_ }
  intro b f
  apply d.injective
  apply LinearMap.ext
  intro a
  let f' : D := f
  let a' : U₊ := a
  change ((τ).dualEnvelopingModule (M := V)).smul
      (PBW.envelopingMap (nPos H Δ).incl b) f' (regularVector H Δ μ a) =
    f' (regularVector H Δ μ (a'*b))
  rw [full_smul_apply,regularVector_mul,transposePositive_ambient]

/-- On the positive nilradical, the full transpose dual of a Verma is injective. -/
theorem positiveFullDual_injective : Injective (positiveFullDual H Δ μ) :=
  (CECoinduced.coefficient_injective (nPos H Δ) (ModuleCat.of K K)).of_iso
    (coinducedEquiv H Δ μ).toModuleIso.symm

end BGG.Verma.FullDualCoinduced