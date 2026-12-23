import BGG.Weight.GradedPolynomialEquivalence

/-! Count a homogeneous basis degree by degree. Ordinary monomials
and weighted monomials times the invariant-linear basis count the
same graded vector spaces. -/
set_option Elab.async false
noncomputable section
namespace BGG.GradedPolynomialExtension
open Module MvPolynomial
open scoped Classical
variable {K σ ι : Type*} [Field K] {A : Subalgebra K (MvPolynomial σ K)}
local notation "P" => MvPolynomial σ K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {E : Data A ι} {J : Type*} [Fintype J] (s : Selection E J)


theorem piece_finrank {T : Type*} (b : Basis T K (P)) (l : T → ℕ)
    (hb : ∀ t, (b t).IsHomogeneous (l t)) (n : ℕ) :
    finrank K (homogeneousSubmodule σ K n) = Nat.card {t // l t = n} := by
  let v := fun t : {t // l t = n} => b t.val
  let S := Submodule.span K (Set.range v)
  have hi : LinearIndependent K v := b.linearIndependent.comp _ Subtype.val_injective
  have he : S = homogeneousSubmodule σ K n := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      rw [← t.property]
      exact hb _
    · intro p hp
      have ht : p ∈ Submodule.span K (Set.range b) := by rw [b.span_eq];trivial
      rw [← homogeneousComponent_eq_self (show p.IsHomogeneous n from hp)]
      clear hp
      induction ht using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨t,rfl⟩ := hq
        rw [homogeneousComponent_of_mem (hb t)]
        split_ifs with h
        · exact Submodule.subset_span ⟨⟨t,h.symm⟩,rfl⟩
        · exact S.zero_mem
      | zero => rw [map_zero];exact S.zero_mem
      | add _ _ _ _ hq hr => rw [map_add];exact S.add_mem hq hr
      | smul r _ _ hq => rw [map_smul];exact S.smul_mem r hq
  rw [← he]
  exact Module.finrank_eq_nat_card_basis (Basis.span hi)

theorem monomial_count (n : ℕ) :
    finrank K (homogeneousSubmodule σ K n) = Nat.card {m : σ →₀ ℕ // m.degree = n} := by
  apply piece_finrank (basisMonomials σ K) Finsupp.degree _ n
  intro m
  rw [coe_basisMonomials]
  exact isHomogeneous_monomial _ rfl

variable [Fintype ι] [Fintype σ] [CharZero K]

def towerBasis : Basis ((J →₀ ℕ) × ι) K (P) :=
  ((basisMonomials J K).map (polynomialEquiv s).toLinearEquiv).smulTower E.basis

theorem generator_monomial (m : J →₀ ℕ) :
    ((polynomialEquiv s (monomial m 1)).val).IsHomogeneous (Finsupp.weight s.degree m) := by
  rw [polynomialEquiv_apply,monic_monomial_eq,Finsupp.prod,map_prod,Finsupp.weight_apply,Finsupp.sum]
  refine IsHomogeneous.prod _ _ _ ?_
  intro j _
  rw [map_pow,aeval_X,smul_eq_mul,mul_comm]
  exact (s.homogeneous j).pow (m j)

theorem towerBasis_homogeneous (t : (J →₀ ℕ) × ι) :
    (towerBasis s t).IsHomogeneous (Finsupp.weight s.degree t.1 + E.degree t.2) := by
  rw [towerBasis,Basis.smulTower_apply,Basis.map_apply,coe_basisMonomials]
  exact (generator_monomial s t.1).mul (E.homogeneous t.2)

theorem towerBasis_count (n : ℕ) :
    finrank K (homogeneousSubmodule σ K n) =
      Nat.card {t : (J →₀ ℕ) × ι // Finsupp.weight s.degree t.1 + E.degree t.2 = n} :=
  piece_finrank (towerBasis s) _ (towerBasis_homogeneous s) n

end BGG.GradedPolynomialExtension
