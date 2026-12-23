import BGG.Weight.IntegralCharacterLattice

/-! Finite-dimensional characters in the group ring of the integral
weight lattice, including multiplication and the Weyl action. -/
set_option Elab.async false
noncomputable section
namespace BGG.FiniteCharacter
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open scoped TensorProduct
local notation "Λ" => integralLattice H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)


def actionOnRing (g : W) : AddMonoidAlgebra ℤ (Λ) ≃+* AddMonoidAlgebra ℤ (Λ) :=
  AddMonoidAlgebra.mapDomainRingEquiv ℤ (latticeAction H Δ g)

theorem actionOnRing_coeff (g : W) (a : AddMonoidAlgebra ℤ (Λ)) (μ : Λ) :
    (actionOnRing H Δ g a).coeff (latticeAction H Δ g μ) = a.coeff μ := by
  change (Finsupp.mapDomain (latticeAction H Δ g) a.coeff) (latticeAction H Δ g μ) = _
  exact Finsupp.mapDomain_apply_of_injective (latticeAction H Δ g).injective _ _

theorem actionOnRing_exp (g : W) (μ : Λ) :
    actionOnRing H Δ g (exp μ) = exp (latticeAction H Δ g μ) :=
  AddMonoidAlgebra.mapDomain_single

theorem actionOnRing_mul (g r : W) (a : AddMonoidAlgebra ℤ (Λ)) :
    actionOnRing H Δ (g*r) a = actionOnRing H Δ g (actionOnRing H Δ r a) := by
  apply AddMonoidAlgebra.coeff_injective
  ext μ
  obtain ⟨ν,rfl⟩ := (latticeAction H Δ (g*r)).surjective μ
  rw [actionOnRing_coeff,show latticeAction H Δ (g*r) ν =
    latticeAction H Δ g (latticeAction H Δ r ν) from Subtype.ext (mul_smul g r ν.val),
    actionOnRing_coeff,actionOnRing_coeff]

theorem actionOnRing_one (a : AddMonoidAlgebra ℤ (Λ)) : actionOnRing H Δ 1 a = a := by
  apply AddMonoidAlgebra.coeff_injective
  ext μ
  have he := actionOnRing_coeff H Δ 1 a μ
  rw [show latticeAction H Δ 1 μ = μ from Subtype.ext (one_smul _ _)] at he
  exact he

variable {M N : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M] [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]
    [Module.Finite K N]

theorem exists_lattice_character (hM : WeightSemisimple K H M) :
    ∃ a : AddMonoidAlgebra ℤ (Λ), inclusion H Δ a = character hM := by
  obtain ⟨b,μ,hb⟩ := hM.exists_fin_weightBasis
  let ν := fun i => (⟨μ i,weight_integral H Δ (μ i) (b i) (b.ne_zero i) (hb i)⟩ : Λ)
  refine ⟨∑ i, exp (ν i),?_⟩
  rw [map_sum,character_eq_basis_sum hM b μ hb]
  exact Finset.sum_congr rfl fun i _ => inclusion_exp H Δ (ν i)

def latticeCharacter (hM : WeightSemisimple K H M) : AddMonoidAlgebra ℤ (Λ) :=
  (exists_lattice_character H Δ hM).choose

theorem include_latticeCharacter (hM : WeightSemisimple K H M) :
    inclusion H Δ (latticeCharacter H Δ hM) = character hM :=
  (exists_lattice_character H Δ hM).choose_spec

theorem latticeCharacter_coeff (hM : WeightSemisimple K H M) (μ : Λ) :
    (latticeCharacter H Δ hM).coeff μ = (weightCharacter (M:=M) μ.val : ℤ) := by
  rw [← inclusion_coeff H Δ,include_latticeCharacter,character_coeff]

theorem latticeCharacter_tensor [IsAlgClosed K] (hM : WeightSemisimple K H M)
    (hN : WeightSemisimple K H N) :
    latticeCharacter H Δ (FiniteRepresentation.weightSemisimple (M:=M ⊗[K] N) H) =
      latticeCharacter H Δ hM * latticeCharacter H Δ hN := by
  apply inclusion_injective H Δ
  rw [map_mul,include_latticeCharacter,include_latticeCharacter,include_latticeCharacter]
  obtain ⟨b,μ,hb⟩ := hM.exists_fin_weightBasis
  obtain ⟨c,ν,hc⟩ := hN.exists_fin_weightBasis
  have ht (p : Fin (finrank K M) × Fin (finrank K N)) (t : H) :
      ⁅(t:L),(b.tensorProduct c) p⁆ = (μ p.1 + ν p.2) t • (b.tensorProduct c) p := by
    have hx : ⁅(t:L),b p.1⁆ = μ p.1 t • b p.1 := hb p.1 t
    have hy : ⁅(t:L),c p.2⁆ = ν p.2 t • c p.2 := hc p.2 t
    rw [Basis.tensorProduct_apply,TensorProduct.LieModule.lie_tmul_right,hx,hy,
      ← TensorProduct.smul_tmul',TensorProduct.tmul_smul,← add_smul]
    rfl
  rw [character_eq_basis_sum hM b μ hb,character_eq_basis_sum hN c ν hc,
    character_eq_basis_sum (FiniteRepresentation.weightSemisimple (M:=M ⊗[K] N) H)
      (b.tensorProduct c) (fun p => μ p.1+ν p.2) ht,
    Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum,exp_mul]

theorem latticeCharacter_invariant [IsAlgClosed K] (hM : WeightSemisimple K H M) (g : W) :
    actionOnRing H Δ g (latticeCharacter H Δ hM) = latticeCharacter H Δ hM := by
  apply AddMonoidAlgebra.coeff_injective
  ext μ
  obtain ⟨ν,rfl⟩ := (latticeAction H Δ g).surjective μ
  rw [actionOnRing_coeff,latticeCharacter_coeff,latticeCharacter_coeff]
  exact congrArg Nat.cast (WeightReflection.weightCharacter_weyl (M:=M) H g ν.val).symm

end BGG.FiniteCharacter
