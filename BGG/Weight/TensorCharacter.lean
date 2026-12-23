import BGG.Weight.FormalRing
import BGG.Weight.Tensor
import BGG.Weight.Character
import BGG.Weight.FiniteBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section
namespace BGG
open Module
open scoped TensorProduct
variable {K H M N I J : Type*} [Field K] [LieRing H] [LieAlgebra K H]
  [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]
  [AddCommGroup N] [Module K N] [LieRingModule H N] [LieModule K H N]

 theorem finite_weightBasis_fiber (b : Basis J K N) (ψ : J → H →ₗ[K] K)
    (hb : ∀ j h, ⁅h,b j⁆ = ψ j h • b j) (ν : H →ₗ[K] K)
    [Module.Finite K (LieModule.weightSpace N ν)] : Finite {j : J // ψ j = ν} := by
  let v : {j : J // ψ j = ν} → LieModule.weightSpace N ν := fun j =>
    ⟨b j.val, (LieModule.mem_weightSpace ν _).mpr (fun h => by rw [hb, j.property])⟩
  have hv : LinearIndependent K v :=
    LinearIndependent.of_comp (LieModule.weightSpace N ν).toSubmodule.subtype
      (b.linearIndependent.comp _ Subtype.val_injective)
  exact hv.finite

/-- Tensor characters with a finite homogeneous basis are the finite sum of weight translates. -/
theorem weightCharacter_tensor_of_weightBases [Fintype I]
    (b : Basis I K M) (c : Basis J K N) (χ : I → H →ₗ[K] K) (ψ : J → H →ₗ[K] K)
    (hb : ∀ i h, ⁅h,b i⁆ = χ i h • b i) (hc : ∀ j h, ⁅h,c j⁆ = ψ j h • c j)
    (hfin : ∀ ν : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace N ν))
    (ν : H →ₗ[K] K) :
    weightCharacter (M:=M ⊗[K] N) ν = ∑ i, weightCharacter (M:=N) (ν-χ i) := by
  classical
  have ht : ∀ p : I × J, ∀ h, ⁅h,(b.tensorProduct c) p⁆ = (χ p.1+ψ p.2) h • (b.tensorProduct c) p := by
    intro p h
    rw [Basis.tensorProduct_apply]
    exact (LieModule.mem_weightSpace _ _).mp
      (tmul_mem_weightSpace (χ p.1) (ψ p.2)
        ((LieModule.mem_weightSpace _ _).mpr (hb p.1))
        ((LieModule.mem_weightSpace _ _).mpr (hc p.2))) h
  rw [weightCharacter_eq_card_basis (b.tensorProduct c) (fun p => χ p.1+ψ p.2) ht]
  let e : {p : I × J // χ p.1+ψ p.2=ν} ≃ (Σ i : I, {j : J // ψ j=ν-χ i}) :=
    { toFun := fun p => ⟨p.val.1, p.val.2, by exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans p.property)⟩
      invFun := fun p => ⟨(p.1,p.2.val), by rw [p.2.property]; abel⟩
      left_inv := fun p => by rfl
      right_inv := fun p => by rfl }
  letI (i : I) : Finite {j : J // ψ j=ν-χ i} := by
    letI := hfin (ν-χ i)
    exact finite_weightBasis_fiber c ψ hc (ν-χ i)
  rw [Nat.card_congr e, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  exact (weightCharacter_eq_card_basis c ψ hc (ν-χ i)).symm

/-- Basis-free second factor: the finite factor contributes one translate per basis vector. -/
theorem weightCharacter_tensor_finite [LieRing.IsNilpotent H] [Fintype I]
    (b : Basis I K M) (χ : I → H →ₗ[K] K)
    (hb : ∀ i h, ⁅h,b i⁆ = χ i h • b i)
    (hN : WeightSemisimple K H N)
    (hfin : ∀ ν : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace N ν))
    (ν : H →ₗ[K] K) :
    weightCharacter (M:=M ⊗[K] N) ν = ∑ i, weightCharacter (M:=N) (ν-χ i) := by
  classical
  let W : (H →ₗ[K] K) → Submodule K N := fun ψ => (LieModule.weightSpace N ψ).toSubmodule
  have hD : DirectSum.IsInternal W :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (weightSpaces_iSupIndep K H N) (LieSubmodule.iSup_toSubmodule_eq_top.mpr hN)
  letI (ψ : H →ₗ[K] K) : Module.Finite K (W ψ) := hfin ψ
  let c := hD.collectedBasis (fun ψ => Module.finBasis K (W ψ))
  apply weightCharacter_tensor_of_weightBases b c χ (fun j => j.1) hb _ hfin ν
  intro j h
  exact (LieModule.mem_weightSpace _ _).mp (hD.collectedBasis_mem _ j) h

theorem weightCharacter_eq_sum_delta [Fintype I]
    (b : Basis I K M) (χ : I → H →ₗ[K] K)
    (hb : ∀ i h, ⁅h,b i⁆ = χ i h • b i) (ν : H →ₗ[K] K) :
    (weightCharacter (M:=M) ν : ℤ) = ∑ i, weightDelta (χ i) ν := by
  classical
  rw [weightCharacter_eq_card_basis b χ hb]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype, weightDelta, eq_comm]

theorem convolution_sum_delta {V A : Type*} [AddCommGroup V] [Fintype A]
    (χ : A → V) (f : V → ℤ) (ν : V) :
    convolution (fun μ => ∑ i, weightDelta (χ i) μ) f ν = ∑ i, f (ν-χ i) := by
  classical
  unfold convolution
  simp_rw [Finset.sum_mul]
  rw [finsum_sum_comm]
  · exact Finset.sum_congr rfl (fun i _ => weightDelta_convolution (χ i) ν f)
  · intro i hi
    apply (Set.finite_singleton (χ i)).subset
    intro μ hμ
    by_contra hn
    exact hμ (by simp [weightDelta, show μ ≠ χ i from hn])

/-- The tensor character is convolution with the finite ordinary-weight factor. -/
theorem weightCharacter_tensor_convolution [LieRing.IsNilpotent H] [Module.Finite K M]
    (hM : WeightSemisimple K H M) (hN : WeightSemisimple K H N)
    (hfin : ∀ ν : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace N ν))
    (ν : H →ₗ[K] K) :
    (weightCharacter (M:=M ⊗[K] N) ν : ℤ) =
      convolution (fun μ => (weightCharacter (M:=M) μ : ℤ))
        (fun μ => (weightCharacter (M:=N) μ : ℤ)) ν := by
  classical
  obtain ⟨b,χ,hb⟩ := hM.exists_fin_weightBasis
  simp_rw [weightCharacter_eq_sum_delta b χ hb]
  rw [convolution_sum_delta, weightCharacter_tensor_finite b χ hb hN hfin]
  simp

end BGG




