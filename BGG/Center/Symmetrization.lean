import BGG.Enveloping.PBW.Basis
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Fin

/-! Characteristic-zero symmetrization of products, with no reductivity assumptions. -/
noncomputable section
namespace BGG.Center
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]

/-- The normalized permutation average is a genuine multilinear map. -/
def symmetrizedProduct (n : ℕ) : MultilinearMap K (fun _ : Fin n => A) A :=
  ((n.factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin n),
    (MultilinearMap.mkPiAlgebraFin K n A).domDomCongr σ

@[simp] theorem symmetrizedProduct_apply {n : ℕ} (v : Fin n → A) :
    symmetrizedProduct (K := K) n v = (n.factorial : K)⁻¹ •
      ∑ σ : Equiv.Perm (Fin n), (List.ofFn fun i => v (σ i)).prod := by
  simp [symmetrizedProduct, MultilinearMap.mkPiAlgebraFin_apply]

/-- Symmetrization is independent of the ordering of the factors. -/
theorem symmetrizedProduct_permute {n : ℕ} (v : Fin n → A) (τ : Equiv.Perm (Fin n)) :
    symmetrizedProduct (K := K) n (v ∘ τ) = symmetrizedProduct (K := K) n v := by
  simp only [symmetrizedProduct_apply]
  congr 1
  have h := Equiv.sum_comp (Equiv.mulLeft τ)
    (fun σ : Equiv.Perm (Fin n) => (List.ofFn fun i => v (σ i)).prod)
  exact h
/-- On repeated equal factors the normalization gives the ordinary power. -/
@[simp] theorem symmetrizedProduct_const (n : ℕ) (a : A) :
    symmetrizedProduct (K := K) n (fun _ => a) = a ^ n := by
  rw [symmetrizedProduct_apply]
  simp only [List.ofFn_const, List.prod_replicate, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀]
  · exact one_smul K _
  · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private theorem commutator_product {n : ℕ} (x : A) (v : Fin n → A) :
    ⁅x, (List.ofFn v).prod⁆ =
      ∑ i, (List.ofFn (Function.update v i ⁅x, v i⁆)).prod := by
  induction n with
  | zero => simp [Ring.lie_def]
  | succ n ih =>
    obtain ⟨a, v, rfl⟩ := Fin.exists_cons v
    rw [List.ofFn_cons, List.prod_cons]
    have hm (a b : A) : ⁅x,a*b⁆ = ⁅x,a⁆*b+a*⁅x,b⁆ := by
      simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
      abel
    rw [hm, ih, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update,
      List.ofFn_cons, List.prod_cons, Finset.mul_sum]

/-- The commutator of a symmetrized product is the permutation average of the
Leibniz expansion. This is the characteristic-zero invariant-lifting mechanism. -/
theorem lie_symmetrizedProduct_expansion {n : ℕ} (x : A) (v : Fin n → A) :
    ⁅x, symmetrizedProduct (K := K) n v⁆ = (n.factorial : K)⁻¹ •
      ∑ σ : Equiv.Perm (Fin n), ∑ i,
        (List.ofFn (Function.update (fun j => v (σ j)) i ⁅x, v (σ i)⁆)).prod := by
  rw [symmetrizedProduct_apply, lie_smul, lie_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro σ hσ
  exact commutator_product x _

/-- Symmetrization intertwines the commutator with the sum of the adjoint
actions on its tensor factors. -/
theorem lie_symmetrizedProduct {n : ℕ} (x : A) (v : Fin n → A) :
    ⁅x, symmetrizedProduct (K := K) n v⁆ =
      ∑ i, symmetrizedProduct (K := K) n (Function.update v i ⁅x,v i⁆) := by
  rw [lie_symmetrizedProduct_expansion]
  simp only [symmetrizedProduct_apply]
  rw [← Finset.smul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ hσ
  symm
  rw [← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro i hi
  congr 2
  funext j
  by_cases hji : j = i
  · subst j
    simp
  · have hσji : σ j ≠ σ i := fun h => hji (σ.injective h)
    simp [Function.update_of_ne hji, Function.update_of_ne hσji]

section Enveloping
variable {L : Type*} [LieRing L] [LieAlgebra K L]

/-- Symmetrization of Lie-algebra vectors inside their actual enveloping algebra. -/
def symmetrizedEnveloping (n : ℕ) :
    MultilinearMap K (fun _ : Fin n => L) (UniversalEnvelopingAlgebra K L) :=
  (symmetrizedProduct (K := K) n).compLinearMap
    (fun _ => (UniversalEnvelopingAlgebra.ι K : L →ₗ⁅K⁆ _).toLinearMap)

@[simp] theorem symmetrizedEnveloping_apply {n : ℕ} (v : Fin n → L) :
    symmetrizedEnveloping (K := K) n v = symmetrizedProduct (K := K) n
      (fun i => UniversalEnvelopingAlgebra.ι K (v i)) := rfl

/-- The explicit enveloping symmetrization is equivariant for the adjoint action. -/
theorem lie_symmetrizedEnveloping {n : ℕ} (x : L) (v : Fin n → L) :
    ⁅UniversalEnvelopingAlgebra.ι K x, symmetrizedEnveloping (K := K) n v⁆ =
      ∑ i, symmetrizedEnveloping (K := K) n (Function.update v i ⁅x,v i⁆) := by
  simp only [symmetrizedEnveloping_apply, lie_symmetrizedProduct]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  funext j
  by_cases hji : j = i
  · subst j
    simp [LieHom.map_lie]
  · simp only [Function.update_of_ne hji]

end Enveloping
end BGG.Center






