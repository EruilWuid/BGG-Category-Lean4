import BGG.Weight.WeylDividedDifferenceInvariant
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Coprime.Lemmas

/-! The coroot discriminant and the principal module of anti-invariant polynomials. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight
open scoped Classical

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "Φ" => rootSystem H
local notation "ℓ" => cartanPolynomialGenerator H Δ
local notation "P" => RootWords.positiveRoots (rootSystem H) Δ
attribute [local instance] rootIndexNeg

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

/-- The polynomial coroot line for an arbitrary root of the actual Lie algebra. -/
def rootLine (i : H.root) : A := ℓ ((Φ).coroot i)

theorem rootLine_ne_zero (i : H.root) : rootLine H Δ i ≠ 0 := by
  intro hz
  have he := congrArg (MvPolynomial.aeval (weightCoordinates H Δ ((Φ).root i))) hz
  rw [rootLine,eval_cartanPolynomialGenerator,map_zero] at he
  have ht : (Φ).root i ((Φ).coroot i) = (2:K) := (Φ).root_coroot_two i
  exact two_ne_zero (ht.symm.trans he)

theorem rootLine_totalDegree (i : H.root) : (rootLine H Δ i).totalDegree = 1 :=
  (basisLinearPolynomial_homogeneous (cartanBasis H Δ) ((Φ).coroot i)).totalDegree (rootLine_ne_zero H Δ i)

theorem rootLine_neg (i : H.root) : rootLine H Δ (-i) = -rootLine H Δ i := by
  change ℓ ((Φ).coroot ((Φ).reflectionPerm i i)) = -ℓ ((Φ).coroot i)
  rw [(Φ).coroot_reflectionPerm,(Φ).coreflection_apply_self,map_neg]

theorem reflect_rootLine (i : Δ.support) (a : H.root) :
    reflect H Δ i (rootLine H Δ a) = rootLine H Δ ((Φ).reflectionPerm i a) := by
  rw [rootLine,reflect_generator,rootLine,(Φ).coroot_reflectionPerm,(Φ).coreflection_apply_coroot,
    map_sub,map_smul]
  rfl

/-- Every root line is an irreducible polynomial. -/
theorem rootLine_irreducible (i : H.root) : Irreducible (rootLine H Δ i) := by
  apply MvPolynomial.irreducible_of_totalDegree_eq_one (rootLine_totalDegree H Δ i)
  intro r hr
  apply isUnit_iff_ne_zero.mpr
  intro h
  apply rootLine_ne_zero H Δ i
  apply MvPolynomial.ext
  intro s
  simpa [h] using hr s

/-- The Cartan linear polynomial map is injective because the polynomial variables are independent. -/
theorem cartanPolynomialGenerator_injective : Function.Injective (ℓ) :=
  (cartanBasis H Δ).injective_constr_of_linearIndependent
    (MvPolynomial.linearIndependent_X (σ := Δ.support) (R := K))

/-- Distinct positive coroot lines do not divide each other. -/
theorem rootLine_not_dvd {i j : H.root} (hi : Δ.IsPos i) (hj : Δ.IsPos j) (hne : i ≠ j) :
    ¬ rootLine H Δ i ∣ rootLine H Δ j := by
  rintro ⟨p,hp⟩
  have hp0 : p ≠ 0 := by
    intro hz
    exact rootLine_ne_zero H Δ j (by simpa [hz] using hp)
  have ht := congrArg MvPolynomial.totalDegree hp
  rw [rootLine_totalDegree,totalDegree_mul_of_isDomain (rootLine_ne_zero H Δ i) hp0,rootLine_totalDegree] at ht
  let c := p.coeff 0
  have hc : p = MvPolynomial.C c := (totalDegree_eq_zero_iff_eq_C (p := p)).mp (by omega)
  have he : ℓ ((Φ).coroot j) = ℓ (c • (Φ).coroot i) := by
    rw [map_smul,Algebra.smul_def]
    change ℓ ((Φ).coroot j) = MvPolynomial.C c * ℓ ((Φ).coroot i)
    rw [← hc,mul_comm]
    exact hp
  have hlinear := cartanPolynomialGenerator_injective H Δ he
  have hn : (Φ).coroot i ≠ -(Φ).coroot j := by
    intro hn
    have h : i = -j := by
      apply (Φ).coroot.injective
      change (Φ).coroot i = (Φ).coroot ((Φ).reflectionPerm j j)
      rw [(Φ).coroot_reflectionPerm,(Φ).coreflection_apply_self]
      exact hn
    exact ((RootPairing.Base.IsPos.neg_iff_not Δ j).mp (h ▸ hi)) hj
  have hLI := RootPairing.IsReduced.linearIndependent (Φ).flip hne hn
  rw [LinearIndependent.pair_iff] at hLI
  have hz : (-c) • (Φ).flip.root i + (1:K) • (Φ).flip.root j = 0 := by
    change (-c) • (Φ).coroot i + (1:K) • (Φ).coroot j = 0
    rw [neg_smul,one_smul,hlinear,neg_add_cancel]
  exact one_ne_zero (hLI (-c) 1 hz).2

/-- The product of all actual positive coroot lines. -/
def discriminant : A := ∏ i ∈ P, rootLine H Δ i

theorem discriminant_ne_zero : discriminant H Δ ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => rootLine_ne_zero H Δ i)

theorem discriminant_totalDegree_le : (discriminant H Δ).totalDegree ≤ (P).card := by
  apply (totalDegree_finsetProd _ _).trans
  simp [rootLine_totalDegree]

/-- A simple reflection negates the discriminant and permutes its remaining positive factors. -/
theorem reflect_discriminant (i : Δ.support) : reflect H Δ i (discriminant H Δ) = -discriminant H Δ := by
  classical
  let f : H.root ≃ H.root := (Φ).reflectionPerm i
  let Q := (P).erase i.val
  have hi : i.val ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Δ.isPos_of_mem_support i.property⟩
  have hmem (a : H.root) (ha : a ∈ Q) : f a ∈ Q := by
    obtain ⟨hne,hpos⟩ := Finset.mem_erase.mp ha
    have hp := (Finset.mem_filter.mp hpos).2
    have hfp := (simpleReflection_isPos_iff H Δ hp i).mpr hne
    have hfne : f a ≠ i.val := by
      intro he
      have : Δ.IsPos (f (f a)) := by
        have hff : f (f a) = a := (Φ).reflectionPerm_involutive i a
        rw [hff]
        exact hp
      rw [he] at this
      exact ((simpleReflection_isPos_iff H Δ (Δ.isPos_of_mem_support i.property) i).mp this) rfl
    exact Finset.mem_erase.mpr ⟨hfne,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfp⟩⟩
  have himage : Q.image f = Q := by
    ext a
    constructor
    · rintro h
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
      exact hmem b hb
    · intro ha
      exact Finset.mem_image.mpr ⟨f a,hmem a ha,(Φ).reflectionPerm_involutive i a⟩
  have he : ∏ a ∈ Q, rootLine H Δ (f a) = ∏ a ∈ Q, rootLine H Δ a := by
    rw [← Finset.prod_image f.injective.injOn,himage]
  have hprod : discriminant H Δ = (∏ a ∈ Q, rootLine H Δ a) * rootLine H Δ i :=
    (Finset.prod_erase_mul P (rootLine H Δ) hi).symm
  rw [hprod,map_mul,map_prod]
  simp only [reflect_rootLine]
  change (∏ a ∈ Q, rootLine H Δ (f a)) * rootLine H Δ (-i.val) = _
  rw [he,rootLine_neg,mul_neg]

/-- An anti-invariant polynomial is divisible by every actual coroot line. -/
theorem rootLine_dvd_of_anti (p : A) (hp : ∀ i : Δ.support, reflect H Δ i p = -p) (a : H.root) :
    rootLine H Δ a ∣ p := by
  apply Δ.induction_reflect a
  · intro i hi
    change rootLine H Δ (-i) ∣ p
    rw [rootLine_neg,neg_dvd]
    exact hi
  · intro i hi
    let j : Δ.support := ⟨i,hi⟩
    have ht := line_dvd_sub_reflect H Δ j p
    rw [hp,sub_neg_eq_add,← two_mul] at ht
    change rootLine H Δ i ∣ (2:A)*p at ht
    have hunit : IsUnit (2:A) := by
      change IsUnit (algebraMap K A (2:K))
      exact (isUnit_iff_ne_zero.mpr (two_ne_zero : (2:K) ≠ 0)).map (algebraMap K A)
    exact (hunit.dvd_mul_left.mp ht)
  · intro i j hi hj
    let k : Δ.support := ⟨j,hj⟩
    have ht := map_dvd (reflect H Δ k) hi
    rw [reflect_rootLine,hp,dvd_neg] at ht
    exact ht

/-- The product of the distinct positive coroot lines divides every anti-invariant. -/
theorem discriminant_dvd_of_anti (p : A) (hp : ∀ i : Δ.support, reflect H Δ i p = -p) :
    discriminant H Δ ∣ p := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro i hi j hj hne
    exact (rootLine_irreducible H Δ i).isRelPrime_iff_not_dvd.mpr
      (rootLine_not_dvd H Δ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hne)
  · intro i _
    exact rootLine_dvd_of_anti H Δ p hp i

/-- The quotient by the discriminant is invariant because both numerator and discriminant are anti-invariant. -/
theorem exists_invariant_factor (p : A) (hp : ∀ i : Δ.support, reflect H Δ i p = -p) :
    ∃ q ∈ ordinaryInvariants H Δ, p = discriminant H Δ*q := by
  obtain ⟨q,he⟩ := discriminant_dvd_of_anti H Δ p hp
  refine ⟨q,(mem_ordinaryInvariants H Δ q).mpr ?_,he⟩
  intro i
  have h := congrArg (reflect H Δ i) he
  rw [hp,map_mul,reflect_discriminant,he,neg_mul,neg_inj] at h
  exact (mul_left_cancel₀ (discriminant_ne_zero H Δ) h).symm

end BGG.Center.WeylReflectionPolynomial
