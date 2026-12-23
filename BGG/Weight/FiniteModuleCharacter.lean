import BGG.Weight.FiniteCharacter
import BGG.Weight.TensorCharacter
import BGG.Weight.ContragredientCharacter

/-! Group ring characters of finite weight modules (§1.14). -/
noncomputable section
namespace BGG.FiniteCharacter

open Module
open scoped TensorProduct Classical

variable {K H M N I : Type*} [Field K] [LieRing H] [LieAlgebra K H]
  [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]
  [AddCommGroup N] [Module K N] [LieRingModule H N] [LieModule K H N]

/-- The coefficient at a weight counts the vectors of that weight in a homogeneous basis. -/
theorem basis_sum_coeff [Fintype I] (b : Basis I K M) (χ : I → H →ₗ[K] K)
    (hb : ∀ i h, ⁅h,b i⁆ = χ i h • b i) (ν : H →ₗ[K] K) :
    (∑ i, exp (χ i)).coeff ν = (weightCharacter (M := M) ν : ℤ) := by
  rw [weightCharacter_eq_sum_delta b χ hb,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [exp,Finsupp.single_apply,weightDelta,eq_comm]

variable [LieRing.IsNilpotent H] [Module.Finite K M] [Module.Finite K N]

/-- The character in the integral group ring of the ambient weight group. -/
def character (hM : WeightSemisimple K H M) : AddMonoidAlgebra ℤ (H →ₗ[K] K) :=
  ∑ i, exp (hM.exists_fin_weightBasis.choose_spec.choose i)

/-- The character records precisely the actual Cartan weight-space dimensions. -/
theorem character_coeff (hM : WeightSemisimple K H M) (ν : H →ₗ[K] K) :
    (character hM).coeff ν = (weightCharacter (M := M) ν : ℤ) :=
  basis_sum_coeff hM.exists_fin_weightBasis.choose _ hM.exists_fin_weightBasis.choose_spec.choose_spec ν

/-- The sum defining the character is independent of the chosen weight basis. -/
theorem character_eq_basis_sum (hM : WeightSemisimple K H M) [Fintype I]
    (b : Basis I K M) (χ : I → H →ₗ[K] K) (hb : ∀ i h, ⁅h,b i⁆ = χ i h • b i) :
    character hM = ∑ i, exp (χ i) := by
  apply AddMonoidAlgebra.coeff_injective
  ext ν
  rw [character_coeff,basis_sum_coeff b χ hb]

/-- Summing the weight multiplicities recovers the dimension. -/
theorem character_total (hM : WeightSemisimple K H M) :
    pair (fun _ => (1 : K)) (character hM) = (finrank K M : K) := by
  simp [character,map_sum]

/-- Ordinary duality reverses all weight labels. -/
theorem character_dual_coeff (hM : WeightSemisimple K H M)
    (ν : H →ₗ[K] K) :
    (character hM.dual).coeff ν = (character hM).coeff (-ν) := by
  rw [character_coeff,character_coeff,hM.weightCharacter_dual]

/-- Tensor product is multiplication in the finite integral group ring. -/
theorem character_tensor (hM : WeightSemisimple K H M) (hN : WeightSemisimple K H N) :
    character (hM.tensor hN) = character hM * character hN := by
  obtain ⟨b,χ,hb⟩ := hM.exists_fin_weightBasis
  obtain ⟨c,ψ,hc⟩ := hN.exists_fin_weightBasis
  have ht (p : Fin (finrank K M) × Fin (finrank K N)) (h : H) :
      ⁅h,(b.tensorProduct c) p⁆ = (χ p.1 + ψ p.2) h • (b.tensorProduct c) p := by
    rw [Basis.tensorProduct_apply]
    exact (LieModule.mem_weightSpace _ _).mp
      (tmul_mem_weightSpace (χ p.1) (ψ p.2)
        ((LieModule.mem_weightSpace _ _).mpr (hb p.1))
        ((LieModule.mem_weightSpace _ _).mpr (hc p.2))) h
  rw [character_eq_basis_sum hM b χ hb,character_eq_basis_sum hN c ψ hc,
    character_eq_basis_sum (hM.tensor hN) (b.tensorProduct c) (fun p => χ p.1+ψ p.2) ht,
    Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum,exp_mul]

end BGG.FiniteCharacter
