import BGG.Weight.WeylLowDegreeInvariants
import BGG.Weight.GradedPolynomialDegrees

/-! Chevalley's theorem for the ordinary invariants of the Cartan
reflection representation, including the degree product and the
least degree in positive rank. -/
noncomputable section

namespace BGG.Center.WeylReflectionPolynomial.Chevalley

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight
open scoped Classical

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "R" => ordinaryInvariants H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "D" => weylDividedDifference H Δ
local notation "S" => homogeneousSchubertPolynomial H Δ
local notation "len" => weylLength H Δ

attribute [local instance] finiteWeyl fintypeWeyl
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

open GradedPolynomialExtension
local notation "r" => Fintype.card Δ.support


def extensionData : Data (R) (W) where
  basis := homogeneousBasis H Δ
  degree := weylLength H Δ
  first := 1
  unit := homogeneousBasis_one H Δ
  first_degree := weylLength_one H Δ
  homogeneous := homogeneousBasis_degree H Δ
  closed d _ := homogeneousComponent_mem_ordinaryInvariants H Δ d

theorem exists_system :
    Nonempty (Selection (extensionData H Δ) (Fin (r))) := by
  obtain ⟨n,⟨s⟩⟩ := exists_selection (extensionData H Δ)
  have he := (degree_formula s).1
  rw [Fintype.card_fin] at he
  subst n
  exact ⟨s⟩

def basicSystem := (exists_system H Δ).some

local notation "F" => basicSystem H Δ

def polynomialIsomorphism : MvPolynomial (Fin (r)) K ≃ₐ[K] (R) :=
  polynomialEquiv (F)

def generator (j : Fin (r)) : A := (F).poly j

def generatorDegree (j : Fin (r)) : ℕ := (F).degree j

theorem generator_eq (j : Fin (r)) :
    (polynomialIsomorphism H Δ (X j)).val = generator H Δ j :=
  polynomialEquiv_X (F) j

theorem generator_homogeneous (j : Fin (r)) :
    (generator H Δ j).IsHomogeneous (generatorDegree H Δ j) := (F).homogeneous j

theorem independent : AlgebraicIndependent K (generator H Δ) :=
  selected_independent (F)

theorem generates : Algebra.adjoin K (Set.range (generator H Δ)) = (R) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (generated (F) _ ?_)
  · rintro _ ⟨j,rfl⟩
    exact (F).mem j
  · intro j
    exact Algebra.subset_adjoin (Set.mem_range_self (f:=generator H Δ) j)

theorem degrees_product : ∏ i, generatorDegree H Δ i = Nat.card (W) :=
  (degree_formula (F)).2.1.trans Nat.card_eq_fintype_card.symm

theorem degrees_lower_bound (j : Fin (r)) : 2 ≤ generatorDegree H Δ j :=
  degree_ge_two (F) (fun _ => no_linear H Δ) j

theorem degrees_minimum (i : Δ.support) : ∃ j, generatorDegree H Δ j = 2 :=
  degree_two (F) (fun _ => no_linear H Δ) (quadratic H Δ)
    (quadratic_mem H Δ) (quadratic_degree H Δ) (quadratic_ne H Δ i)

theorem degrees_length_identity :
    (∑ w : W, (Polynomial.X : Polynomial ℤ)^len w) =
      ∏ j, ∑ k ∈ Finset.range (generatorDegree H Δ j), Polynomial.X^k :=
  (degree_formula (F)).2.2

end BGG.Center.WeylReflectionPolynomial.Chevalley
