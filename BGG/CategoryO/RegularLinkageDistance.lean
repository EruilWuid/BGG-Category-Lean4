import BGG.CategoryO.StrongLinkageDistance
import BGG.Weight.BruhatPredecessor

/-! On a regular integral dot orbit, the chain length used for general Ext
bounds agrees exactly with the Bruhat length difference on comparable pairs. -/
set_option Elab.async false
noncomputable section
namespace BGG.StrongLinkageDistance
open Verma VermaFiniteProjectiveDimension
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
attribute [local instance] VermaHigherExtBounds.linkage_noetherian
  VermaHigherExtBounds.linkage_enoughProjectives VermaHigherExtBounds.linkage_hasExt
local notation "V" => NativeVermaExtensions.vermaObj H Δ
local notation "S" => NativeVermaExtensions.simpleObj H Δ
local notation "O" => CategoryO K L H (nPos H Δ)

open BGG.Weight
variable (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "ℓ" => weylLength H Δ
local notation "d" => fun w : W => Center.dotAction H Δ (Subtype.val w) lam

include hlam in
theorem regular_chain_bound (x y : W) (n : ℕ) (h : hasChain H Δ n ((d) y) ((d) x)) :
    ℓ x + n ≤ ℓ y := by
  induction n generalizing y with
  | zero =>
    have hxy := (dominant_strongLinkage_iff_weylBruhatLE H Δ hlam y x).mp h
    rcases weylBruhatLE_eq_or_length_lt H Δ hxy with rfl|hlt <;> omega
  | succ n ih =>
    obtain ⟨η,hη,hne,ht⟩ := h
    obtain ⟨z,hz,rfl⟩ := VermaHigherExtBounds.dominant_linkage_lift H Δ hlam y hη
    have hzy : z ≠ y := fun he => hne (congrArg (d) he)
    have hlt := (weylBruhatLE_eq_or_length_lt H Δ hz).resolve_left hzy
    have hh := ih z ht
    omega

omit [IsAlgClosed K] in
include hlam in
theorem regular_saturated_chain (x y : W) (h : WeylBruhatLE H Δ x y)
    (n : ℕ) (hn : ℓ x + n = ℓ y) :
    hasChain H Δ n ((d) y) ((d) x) := by
  induction n generalizing y with
  | zero => exact (dominant_strongLinkage_iff_weylBruhatLE H Δ hlam y x).mpr h
  | succ n ih =>
    obtain ⟨z,hxz,hzy,hz⟩ := bruhat_predecessor H Δ h (by omega)
    refine ⟨(d) z,(dominant_strongLinkage_iff_weylBruhatLE H Δ hlam y z).mpr hzy,?_,
      ih z hxz (by omega)⟩
    intro he
    have he' := dominant_weylDot_injective H Δ hlam he
    rw [he'] at hz
    omega

include hlam in
theorem regular_distance_eq (x y : W) (h : WeylBruhatLE H Δ x y) :
    distance H Δ ((d) y) ((d) x) = ℓ y - ℓ x := by
  have hxy := (dominant_strongLinkage_iff_weylBruhatLE H Δ hlam y x).mpr h
  have hu := regular_chain_bound H Δ lam hlam x y _ (distance_attained H Δ hxy)
  have hl := chain_le_distance H Δ
    (regular_saturated_chain H Δ lam hlam x y h (ℓ y - ℓ x) (by omega))
  omega

end BGG.StrongLinkageDistance
