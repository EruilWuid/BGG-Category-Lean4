import BGG.Weight.ParabolicLongest
import BGG.Jantzen.IntegralSubsystemLength
import BGG.Verma.BGGNecessity

/-! The integral Weyl group acts on the full weight space. Lift each
element to the original Weyl group and compare the two dot labels. -/
set_option Elab.async false
noncomputable section
namespace BGG.GabberJoseph
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular Weight
open Jantzen.Deformation RootWords RootWords.Parabolic
open scoped Classical
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "Wt" => H →ₗ[K] K
local notation "ξ" => lam + Center.rho H Δ
local notation "Φ" => rootSystem H
local notation "P" => integralRootPairing H (lam + Center.rho H Δ)
local notation "B" => integralAmbientBase H Δ (lam + Center.rho H Δ)
local notation "A" => {a : H.root // IntegralRoot H (lam + Center.rho H Δ) a}
local notation "W" => RootPairing.weylGroup (integralRootPairing H (lam + Center.rho H Δ))
local notation "G" => rootCosetStabilizer H (lam + Center.rho H Δ)
local notation "χ" => Center.centralCharacter H Δ
local notation "dot" => Center.dotAction H Δ
local notation "σ" => RootPairing.weylGroupToPerm (integralRootPairing H (lam + Center.rho H Δ))
local notation "t" => RootPairing.weylGroup.ofIdx (integralRootPairing H (lam + Center.rho H Δ))
local notation "reg" => ShiftedRegularAntidominant H Δ
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false


theorem lift_exists (w : W) : ∃ g : G, g.val.weightEquiv = w.val.weightEquiv := by
  obtain ⟨a,rfl⟩ := RootWords.word_surjective (P) (B) w
  have ha : integralSimpleWord H Δ (ξ) a ∈ (G) := by
    induction a with
    | nil => exact (G).one_mem
    | cons i a ih =>
      exact (G).mul_mem (integralReflection_mem_rootCosetStabilizer H (ξ) i.val.val i.val.property) ih
  exact ⟨⟨_,ha⟩,integralSimpleWord_weightEquiv H Δ (ξ) a⟩

def lift (w : W) : G := (lift_exists H Δ lam w).choose

local notation "g" => lift H Δ lam

theorem lift_action (w : W) : (g w).val.weightEquiv = w.val.weightEquiv :=
  (lift_exists H Δ lam w).choose_spec

theorem lift_injective : Function.Injective (g) := by
  intro x y he
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective (P)
  change x.val.weightEquiv = y.val.weightEquiv
  rw [← lift_action,← lift_action,he]

theorem lift_mul (x y : W) : g (x*y) = g x * g y := by
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective (Φ)
  change (g (x*y)).val.weightEquiv = _
  rw [lift_action,Subgroup.coe_mul,Subgroup.coe_mul,map_mul]
  change ((x.val*y.val).weightEquiv) = (g x).val.weightEquiv * (g y).val.weightEquiv
  rw [lift_action,lift_action]
  exact map_mul (RootPairing.Equiv.weightHom (P)) x.val y.val

theorem lift_reflection (a : A) :
    (g (t a)).val = RootPairing.Equiv.reflection (Φ) a.val := by
  apply RootPairing.Equiv.weightHom_injective (Φ)
  change (g (t a)).val.weightEquiv = _
  rw [lift_action]
  rfl

def weight (w : W) : Wt := w • (ξ) - ρ

theorem weight_eq (w : W) : weight H Δ lam w = dot (g w).val lam := by
  rw [Center.dotAction,lift_action]
  rfl

theorem weight_central (w : W) : χ (weight H Δ lam w) = χ lam := by
  rw [weight_eq]
  exact AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ ⟨(g w).val,(g w).property.1⟩ lam)

theorem weight_lattice (w : W) : weight H Δ lam w + ρ - (ξ) ∈ rootLattice H := by
  rw [weight_eq,Center.dotAction,sub_add_cancel]
  exact (g w).property.2

theorem reflected_weight (a : A) (w : W) :
    weight H Δ lam (t a*w) = weight H Δ lam w -
      (weight H Δ lam w + ρ) ((Φ).coroot a.val) • (Φ).root a.val := by
  rw [weight_eq,lift_mul,Subgroup.coe_mul,lift_reflection,Center.dotAction_mul,
    Verma.rootDotWeight_eq,weight_eq]

theorem positive_iff (hr : reg lam) (w : W) (a : A) :
    (∃ n : ℕ, 0 < n ∧ (weight H Δ lam w + ρ) ((Φ).coroot a.val) = (n:K)) ↔
      ¬ (B).IsPos (σ w⁻¹ a) := by
  rw [← shiftedRegularAntidominant_positive_value_iff H Δ lam hr,weight,sub_add_cancel]
  change (∃ n : ℕ, 0 < n ∧ (P).coroot' a (w • (ξ)) = (n:K)) ↔ _
  rw [RootWords.coroot_smul]
  rfl

theorem weight_injective (hr : reg lam) : Function.Injective (weight H Δ lam) := by
  intro x y he
  let w := y⁻¹*x
  have hw : weight H Δ lam w = lam := by
    have h : x • (ξ) = y • (ξ) := sub_left_inj.mp he
    rw [weight,show w = y⁻¹*x from rfl,mul_smul,h,inv_smul_smul,add_sub_cancel_right]
  have hi : inversions (P) (B) w⁻¹ = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨hp,hn⟩ := (mem_inversions (P) (B) w⁻¹ a).mp ha
    obtain ⟨k,hk,hval⟩ := (positive_iff H Δ lam hr w a).mpr hn
    rw [hw] at hval
    have hj := hr a.val ((integralAmbientBase_isPos_iff H Δ (ξ) a).mp hp) k (by simpa using hval)
    omega
  have h1 : w = 1 := by
    apply Parabolic.length_zero (P) (B)
    rw [length_eq_card_inverse_inversions,hi,Finset.card_empty]
  exact (inv_mul_eq_one.mp h1).symm

end BGG.GabberJoseph
