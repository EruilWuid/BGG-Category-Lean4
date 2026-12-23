import BGG.Verma.OrbitSimplicity
import BGG.Enveloping.NegativeCartan

/-! The Cartan-valued universal form is nondegenerate on each negative weight space (§3.15). -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
open Enveloping.NegativeCartan PBW
attribute [local instance] lieRingModule lieModule
local notation "U₋" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "UH" => UniversalEnvelopingAlgebra K H
local notation "j" => PBW.envelopingMap (LieSubalgebra.incl (nNeg H Δ))
local notation "κ" => -Center.rho H Δ
local notation "F" => pbwEquiv H Δ (κ)
variable (ν : H →ₗ[K] K)

/-- Actual simultaneous eigenspace of the Cartan derivations on U(n-). -/
def negativePiece : Submodule K U₋ where
  carrier := {x | ∀ h : H, operator H Δ h x = ν h • x}
  zero_mem' := by intro h; simp
  add_mem' := by intro x y hx hy h; rw [map_add,hx h,hy h,smul_add]
  smul_mem' := by intro a x hx h; rw [map_smul,hx h,smul_comm a]

theorem negativePiece_iff (x : U₋) : x ∈ negativePiece H Δ ν ↔
    ∀ h : H, ⁅UniversalEnvelopingAlgebra.ι K (h:L), j x⁆ = ν h • j x := by
  change (∀ h : H, operator H Δ h x = ν h • x) ↔ _
  apply forall_congr'
  intro h
  rw [← inclusion_operator,← map_smul]
  exact (inclusion_injective H Δ).eq_iff.symm

theorem pbw_shift (x : U₋) (h : H) :
    (F).symm (operator H Δ h x) + (κ) h • (F).symm x = ⁅h,(F).symm x⁆ := by
  change _ = UniversalEnvelopingAlgebra.ι K (h:L) • (F).symm x
  rw [pbwEquiv_symm_apply,pbwEquiv_symm_apply,inclusion_operator,Ring.lie_def,
    sub_smul,mul_smul,mul_smul]
  rw [show UniversalEnvelopingAlgebra.ι K (h:L) • generator H Δ (κ) = (κ) h • generator H Δ (κ)
    from HighestWeightQuotient.cartan_generator H (nPos H Δ) (κ) h,smul_comm (j x)]
  abel

theorem mem_weight_iff_piece (x : U₋) :
    (F).symm x ∈ LieModule.weightSpace (Space H Δ (κ)) ((κ)+ν) ↔ x ∈ negativePiece H Δ ν := by
  rw [LieModule.mem_weightSpace]
  change _ ↔ ∀ h : H, operator H Δ h x = ν h • x
  apply forall_congr'
  intro h
  rw [← pbw_shift,LinearMap.add_apply,add_smul,add_comm,add_right_inj]
  exact (show (F).symm (operator H Δ h x) = ν h • (F).symm x ↔ _ by
    rw [← map_smul]
    exact (F).symm.injective.eq_iff)

theorem negativePiece_finite : Module.Finite K (negativePiece H Δ ν) := by
  let T := LieModule.weightSpace (Space H Δ (κ)) ((κ)+ν)
  let := weightSpace_finite H Δ (κ) ((κ)+ν)
  let g : negativePiece H Δ ν →ₗ[K] T :=
    (((F).symm.toLinearMap.comp (negativePiece H Δ ν).subtype).codRestrict T.toSubmodule
      (fun x => (mem_weight_iff_piece H Δ ν _).mpr x.property))
  exact Module.Finite.of_injective g (fun x y h => Subtype.ext
    ((F).symm.injective (congrArg Subtype.val h)))

def piecePairing : negativePiece H Δ ν →ₗ[K] negativePiece H Δ ν →ₗ[K] UH :=
  let a := (j).toLinearMap.comp (negativePiece H Δ ν).subtype
  (Shapovalov.universalPairing H Δ).compl₁₂ a a

theorem piecePairing_specialize (x y : negativePiece H Δ ν) :
    Center.cartanEvaluation H Δ (κ) (piecePairing H Δ ν x y) =
      shapovalovBilin H Δ (κ) ((F).symm x.val) ((F).symm y.val) := by
  rw [pbwEquiv_symm_apply,pbwEquiv_symm_apply]
  change _ = Shapovalov.scalarPairing H Δ (κ) (j x.val * 1) (j y.val * 1)
  rw [mul_one,mul_one,Shapovalov.scalarPairing_apply]
  rfl

theorem piecePairing_nondegenerate : (piecePairing H Δ ν).Nondegenerate := by
  have hn := (shapovalovDeterminant_ne_zero_iff H Δ (κ) ν).mp
    (shapovalovDeterminant_neg_rho H Δ ν)
  have hl : (piecePairing H Δ ν).SeparatingLeft := by
    intro x hx
    let T := LieModule.weightSpace (Space H Δ (κ)) ((κ)+ν)
    let v : T := ⟨(F).symm x.val,(mem_weight_iff_piece H Δ ν _).mpr x.property⟩
    have hv : v = 0 := by
      apply hn.1 v
      intro u
      have hu : (F) u.val ∈ negativePiece H Δ ν :=
        (mem_weight_iff_piece H Δ ν _).mp (by rw [LinearEquiv.symm_apply_apply]; exact u.property)
      have hxy := piecePairing_specialize H Δ ν x ⟨(F) u.val,hu⟩
      rw [hx,map_zero,LinearEquiv.symm_apply_apply] at hxy
      exact hxy.symm
    exact Subtype.ext ((F).symm.injective ((congrArg Subtype.val hv).trans (map_zero _).symm))
  exact ⟨hl,fun y hy => hl y (fun x => (Shapovalov.universalPairing_symmetric H Δ
    (j y.val) (j x.val)).trans (hy x))⟩

end BGG.Verma
