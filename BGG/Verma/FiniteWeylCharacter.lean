import BGG.Verma.WeylCharacterIdentity
import BGG.Weight.FiniteModuleCharacter
import BGG.Weight.WeylLongestComplement

/-! Weyl's character identity with both sides in the finite group ring. -/

noncomputable section
namespace BGG.Verma.FiniteWeylCharacter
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

local instance finiteAut : Finite (rootSystem H).Aut := Center.rootAutomorphism_finite _
local instance finiteWeyl : Fintype W := Fintype.ofFinite _
local instance convolutionRing :
    CommRing (FormalCharacter (K := K) (fun i : Δ.support => (Φ).root i)) := characterRing H Δ
local notation "incl" => toFormal (K := K) Δ.linearIndepOn_root

/-- The alternating numerator using the dot action, with no shift on the character. -/
def alternant (lam : V) : AddMonoidAlgebra ℤ V :=
  ∑ w : W, (-1 : ℤ)^(len w) • exp (Center.dotAction H Δ w.val lam)

/-- The denominator in the finite integral group ring. -/
def denominator : AddMonoidAlgebra ℤ V :=
  ∏ a ∈ P, (1 - exp (-(Φ).root a))

/-- The product over the positive-root finset and the product over the
positive-root subtype give the same bounded character. -/
theorem toFormal_denominator :
    incl (denominator H Δ) = PartitionDenominator.denominator H Δ := by
  let j : AddMonoidAlgebra ℤ V →+* FormalCharacter (K := K)
      (fun i : Δ.support => (Φ).root i) := incl
  change j (denominator H Δ) = _
  rw [denominator,map_prod,PartitionDenominator.denominator]
  rw [← Finset.prod_subtype (P) (p := fun a : H.root => Δ.IsPos a)
    (fun a => by simp [RootWords.positiveRoots])
    (fun a => (1 - FormalCharacter.exponential (-(Φ).root a) :
      FormalCharacter (K := K) (fun i : Δ.support => (Φ).root i)))]
  apply Finset.prod_congr rfl
  intro a _
  rw [map_sub,map_one]
  exact congrArg (fun t => 1 - t) (toFormal_exp (K := K) Δ.linearIndepOn_root (-(Φ).root a))

variable [IsAlgClosed K]

/-- Regrouping the finite alternating sum by length recovers the BGG numerator. -/
theorem toFormal_alternant (lam : V) :
    incl (alternant H Δ lam) = WeylCharacterIdentity.numerator H Δ lam := by
  let m := len (RootWords.longest (Φ) Δ)
  let p (w : W) : FormalCharacter (K := K) (fun i : Δ.support => (Φ).root i) :=
    FormalCharacter.exponential (Center.dotAction H Δ w.val lam)
  let (n : ℕ) := Fintype.ofFinite (WeakBGGCanonicalBiproduct.Layer H Δ n)
  simp only [alternant,map_sum,map_zsmul,toFormal_exp]
  have hbound (w : W) (_ : w ∈ Finset.univ) : len w ∈ Finset.range (m+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (RootWords.length_longest (Φ) Δ w))
  change (∑ w : W, (-1 : ℤ)^(len w) • p w) = ∑ n ∈ Finset.range (m+1),
    (-1 : ℤ)^n • ∑ w : WeakBGGCanonicalBiproduct.Layer H Δ n, p w.val
  rw [← Finset.sum_fiberwise_of_maps_to hbound (fun w => (-1 : ℤ)^(len w) • p w)]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.smul_sum]
  let Y := WeakBGGCanonicalBiproduct.Layer H Δ n
  have huniv : (Finset.univ : Finset Y) =
      (Finset.univ : Finset W).subtype (fun w => len w = n) := by
    ext w
    simp
  rw [huniv,Finset.sum_subtype_eq_sum_filter (fun w => (-1 : ℤ)^n • p w)]
  apply Finset.sum_congr rfl
  intro w hw
  rw [(Finset.mem_filter.mp hw).2]

/-- The denominator identity holds before passage to infinite formal characters. -/
theorem alternant_zero : alternant H Δ 0 = denominator H Δ := by
  apply toFormal_injective (K := K) Δ.linearIndepOn_root
  rw [toFormal_alternant,toFormal_denominator,WeylCharacterIdentity.numerator_zero_eq_root_product]

/-- The character of the actual finite-dimensional simple module, expressed in
a weight basis with one label for each dimension. -/
theorem exists_basis_character (lam : V) (hlam : DominantIntegral H Δ lam) :
    ∃ χ : Fin (finrank K (SimpleQuotient H Δ lam)) → V,
      incl (∑ i, exp (χ i)) = WeylCharacterIdentity.simpleCharacter H Δ lam := by
  let := simpleQuotient_finite_of_dominantIntegral H Δ lam hlam
  obtain ⟨b,χ,hb⟩ := (FiniteRepresentation.weightSemisimple (M := SimpleQuotient H Δ lam) H).exists_fin_weightBasis
  refine ⟨χ,Subtype.ext ?_⟩
  funext μ
  rw [toFormal_apply,basis_sum_coeff b χ hb]
  rfl

/-- Weyl's character formula as a finite integral identity, retaining actual
weight multiplicities and the size of the finite-dimensional module. -/
theorem exists_character_mul_denominator (lam : V) (hlam : DominantIntegral H Δ lam) :
    ∃ χ : Fin (finrank K (SimpleQuotient H Δ lam)) → V,
      (∑ i, exp (χ i)) * denominator H Δ = alternant H Δ lam := by
  obtain ⟨χ,hχ⟩ := exists_basis_character H Δ lam hlam
  refine ⟨χ,toFormal_injective (K := K) Δ.linearIndepOn_root ?_⟩
  rw [map_mul,hχ,toFormal_denominator,toFormal_alternant]
  exact WeylCharacterIdentity.character_mul_root_product H Δ lam hlam

end BGG.Verma.FiniteWeylCharacter
