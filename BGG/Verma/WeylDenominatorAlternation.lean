import BGG.Verma.WeylDenominatorForms
import BGG.Weight.DominantDotBruhat

/-! Anti-invariance and the unshifted alternant form of the Weyl formula (§§2.3--2.4). -/
noncomputable section
namespace BGG.Verma.WeylDenominatorForms
open Weight FiniteWeylCharacter
open LieAlgebra.IsKilling BGG.Lie.RootTriangular Module BGG.FiniteCharacter
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BGG.Verma.simpleLieRingModule BGG.Verma.simpleLieModule
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "Φ" => rootSystem H
local notation "P" => RootWords.positiveRoots (rootSystem H) Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "V" => H →ₗ[K] K
local notation "len" => RootWords.length (rootSystem H) Δ
local notation "ρ" => Center.rho H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

attribute [local instance] FiniteWeylCharacter.finiteAut FiniteWeylCharacter.finiteWeyl
local notation "R" => AddMonoidAlgebra ℤ V

/-- Ordinary Weyl transport of a finite character. -/
def transport (w : W) : R ≃+* R :=
  AddMonoidAlgebra.mapDomainRingEquiv ℤ w.val.weightEquiv.toAddEquiv

@[simp] theorem transport_exp (w : W) (μ : V) :
    transport H w (exp μ) = exp (w • μ) :=
  AddMonoidAlgebra.mapDomainRingEquiv_single w.val.weightEquiv.toAddEquiv (1 : ℤ) μ

/-- The sign of a product is the product of the length signs. -/
theorem length_sign_mul (u v : W) :
    (-1 : ℤ)^(len (u*v)) = (-1 : ℤ)^(len u) * (-1 : ℤ)^(len v) := by
  have hstep (i : Δ.support) (w : W) :
      (-1 : ℤ)^(len (weylSimple H Δ i * w)) = -(-1 : ℤ)^(len w) := by
    rw [← weylLength_eq_rootWords_length,← weylLength_eq_rootWords_length]
    rcases weylLength_simple_mul H Δ w i with h|h
    · rw [h,pow_succ,mul_neg_one]
    · rw [← h,pow_succ,mul_neg_one,neg_neg]
  obtain ⟨a,rfl⟩ := weylWord_surjective H Δ u
  induction a with
  | nil =>
    have h : len 1 = 0 := by rw [← weylLength_eq_rootWords_length,weylLength_one]
    rw [weylWord_nil,one_mul,h,pow_zero,one_mul]
  | cons i a ih => rw [weylWord_cons,mul_assoc,hstep,hstep,ih,neg_mul]

/-- The numerator in ordinary Weyl coordinates. -/
def ordinaryAlternant (μ : V) : R :=
  ∑ w : W, (-1 : ℤ)^(len w) • exp (w • μ)

/-- A common shift turns the dot-action sum into the ordinary-action sum. -/
theorem shift_alternant (lam : V) :
    exp (ρ) * alternant H Δ lam = ordinaryAlternant H Δ (lam + ρ) := by
  rw [alternant,ordinaryAlternant,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro w _
  rw [mul_smul_comm,exp_mul,Center.dotAction,add_comm (ρ),sub_add_cancel]
  rfl

/-- Weyl transport multiplies the ordinary alternant by the sign. -/
theorem transport_alternant (u : W) (μ : V) :
    transport H u (ordinaryAlternant H Δ μ) = (-1 : ℤ)^(len u) • ordinaryAlternant H Δ μ := by
  rw [ordinaryAlternant,map_sum,Finset.smul_sum]
  let f (w : W) := (-1 : ℤ)^(len u) • ((-1 : ℤ)^(len w) • exp (w • μ))
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft u) f)
  apply Finset.sum_congr rfl
  intro w _
  change transport H u _ = (-1 : ℤ)^(len u) • ((-1 : ℤ)^(len (u*w)) • exp ((u*w) • μ))
  rw [map_zsmul,transport_exp,← mul_smul,length_sign_mul,smul_smul,← mul_assoc,← mul_pow]
  simp

variable [IsAlgClosed K]

/-- The Weyl denominator equals the ordinary alternant at rho. -/
theorem q_eq_alternant : q H Δ = ordinaryAlternant H Δ (ρ) := by
  rw [q,← alternant_zero,shift_alternant,zero_add]

/-- The book's q is anti-invariant under every Weyl element. -/
theorem transport_q (u : W) :
    transport H u (q H Δ) = (-1 : ℤ)^(len u) • q H Δ := by
  rw [q_eq_alternant,transport_alternant]

/-- The coefficient at rho is one, including when the root system is empty. -/
theorem q_coeff_rho : (q H Δ).coeff (ρ) = 1 := by
  rw [q_eq_alternant,ordinaryAlternant,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · have h : len 1 = 0 := by rw [← weylLength_eq_rootWords_length,weylLength_one]
    simp [h,exp]
  · intro w _ hw
    have hne : w • ρ ≠ ρ := by
      intro he
      have hz : DominantIntegral H Δ 0 := fun _ => ⟨0,by simp⟩
      apply hw
      apply dominant_weylDot_injective H Δ hz
      change Center.dotAction H Δ w.val 0 = Center.dotAction H Δ 1 0
      rw [Center.dotAction_one,Center.dotAction,zero_add]
      exact sub_eq_zero.mpr he
    simp [exp,hne]

/-- The finite simple character times q is the ordinary alternant at lambda plus rho. -/
theorem character_mul_q (lam : V) (hlam : DominantIntegral H Δ lam) :
    letI := simpleQuotient_finite_of_dominantIntegral H Δ lam hlam
    character (FiniteRepresentation.weightSemisimple (M := SimpleQuotient H Δ lam) H) * q H Δ =
      ordinaryAlternant H Δ (lam + ρ) := by
  let := simpleQuotient_finite_of_dominantIntegral H Δ lam hlam
  let c := character (FiniteRepresentation.weightSemisimple (M := SimpleQuotient H Δ lam) H)
  have hc : toFormal (K := K) Δ.linearIndepOn_root c = WeylCharacterIdentity.simpleCharacter H Δ lam := by
    apply Subtype.ext
    funext μ
    rw [toFormal_apply]
    exact character_coeff _ μ
  have he : c * denominator H Δ = alternant H Δ lam := by
    apply toFormal_injective (K := K) Δ.linearIndepOn_root
    rw [map_mul,hc,toFormal_denominator,toFormal_alternant]
    exact WeylCharacterIdentity.character_mul_root_product H Δ lam hlam
  change c * q H Δ = _
  rw [q,mul_left_comm,he,shift_alternant]

/-- A basis-indexed version keeps the size of the exponential list visible. -/
theorem exists_character_mul_q (lam : V) (hlam : DominantIntegral H Δ lam) :
    ∃ χ : Fin (finrank K (SimpleQuotient H Δ lam)) → V,
      (∑ i, exp (χ i)) * q H Δ = ordinaryAlternant H Δ (lam + ρ) := by
  obtain ⟨χ,hχ⟩ := exists_character_mul_denominator H Δ lam hlam
  refine ⟨χ,?_⟩
  rw [q,mul_left_comm,hχ,shift_alternant]

end BGG.Verma.WeylDenominatorForms
