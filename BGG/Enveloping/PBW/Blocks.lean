import BGG.Enveloping.PBW.Basis
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Multiset.Sort
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Basis.Prod

noncomputable section
namespace BGG.PBW

/-- Sorted words are determined by their multiplicities. -/
def orderedWordMultiset (n : ℕ) : OrderedWord n ≃ Multiset (Fin n) where
  toFun w := w.val
  invFun s := ⟨s.sort, List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)⟩
  left_inv w := by
    apply Subtype.ext
    exact List.mergeSort_eq_self _ w.property.pairwise
  right_inv s := Multiset.sort_eq _ _

def orderedWordCounts (n : ℕ) : OrderedWord n ≃ (Fin n → ℕ) :=
  (orderedWordMultiset n).trans
    (Multiset.toFinsupp.toEquiv.trans Finsupp.equivFunOnFinite)

@[simp] theorem orderedWordCounts_apply {n : ℕ} (w : OrderedWord n) (i : Fin n) :
    orderedWordCounts n w i = w.val.count i := by simp [orderedWordCounts, orderedWordMultiset]

/-- Concatenation of words on two consecutive intervals is sorted. -/
def blockWord {a b : ℕ} (u : OrderedWord a) (v : OrderedWord b) : OrderedWord (a+b) :=
  ⟨u.val.map (Fin.castAdd b) ++ v.val.map (Fin.natAdd a), by
    rw [List.sortedLE_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.sortedLE_iff_pairwise.mpr (u.property.pairwise.map (Fin.castAdd b) (fun x y h => h))
    · exact List.sortedLE_iff_pairwise.mpr (v.property.pairwise.map (Fin.natAdd a) (fun x y h => by simpa using h))
    · intro x hx y hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      exact Fin.le_iff_val_le_val.mpr (by simp; omega)⟩

@[simp] theorem blockWord_count_left {a b : ℕ} (u : OrderedWord a) (v : OrderedWord b) (i : Fin a) :
    (blockWord u v).val.count (Fin.castAdd b i) = u.val.count i := by
  simp only [blockWord, List.count_append,
    List.count_map_of_injective _ _ (Fin.castAdd_injective a b)]
  have h : (v.val.map (Fin.natAdd a)).count (Fin.castAdd b i) = 0 := by
    apply List.count_eq_zero.mpr
    simp only [List.mem_map, not_exists, not_and]
    intro j _ he
    have := congrArg Fin.val he
    simp at this
    omega
  rw [h, add_zero]

@[simp] theorem blockWord_count_right {a b : ℕ} (u : OrderedWord a) (v : OrderedWord b) (i : Fin b) :
    (blockWord u v).val.count (Fin.natAdd a i) = v.val.count i := by
  simp only [blockWord, List.count_append,
    List.count_map_of_injective _ _ (Fin.natAdd_injective b a)]
  have h : (u.val.map (Fin.castAdd b)).count (Fin.natAdd a i) = 0 := by
    apply List.count_eq_zero.mpr
    simp only [List.mem_map, not_exists, not_and]
    intro j _ he
    have := congrArg Fin.val he
    simp at this
    omega
  rw [h, zero_add]

/-- Split a word's multiplicities at the block boundary. -/
def blockCounts (a b : ℕ) : OrderedWord (a+b) ≃ (Fin a → ℕ) × (Fin b → ℕ) :=
  (orderedWordCounts (a+b)).trans
    ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl ℕ)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _))

@[simp] theorem blockCounts_blockWord {a b : ℕ} (u : OrderedWord a) (v : OrderedWord b) :
    blockCounts a b (blockWord u v) = (orderedWordCounts a u, orderedWordCounts b v) := by
  apply Prod.ext <;> funext i <;>
    simp [blockCounts, Equiv.arrowCongr, orderedWordCounts_apply]

/-- The exact PBW index equivalence for two consecutive basis blocks. -/
def blockWordEquiv (a b : ℕ) : OrderedWord a × OrderedWord b ≃ OrderedWord (a+b) :=
  (Equiv.prodCongr (orderedWordCounts a) (orderedWordCounts b)).trans (blockCounts a b).symm

@[simp] theorem blockWordEquiv_apply {a b : ℕ} (u : OrderedWord a) (v : OrderedWord b) :
    blockWordEquiv a b (u,v) = blockWord u v := by
  apply (blockCounts a b).injective
  simp [blockWordEquiv]

end BGG.PBW


namespace BGG.PBW
open Module TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L L₁ L₂ : Type*} [CommRing R]
  [LieRing L] [LieAlgebra R L] [LieRing L₁] [LieAlgebra R L₁]
  [LieRing L₂] [LieAlgebra R L₂]
  {a b : ℕ}

/-- The algebra homomorphism induced by a Lie homomorphism. -/
def envelopingMap (f : L₁ →ₗ⁅R⁆ L) :
    UniversalEnvelopingAlgebra R L₁ →ₐ[R] UniversalEnvelopingAlgebra R L :=
  UniversalEnvelopingAlgebra.lift R ((UniversalEnvelopingAlgebra.ι R).comp f)

@[simp] theorem envelopingMap_iota (f : L₁ →ₗ⁅R⁆ L) (x : L₁) :
    envelopingMap f (UniversalEnvelopingAlgebra.ι R x) = UniversalEnvelopingAlgebra.ι R (f x) := by
  simp [envelopingMap]

/-- Multiplication after the two canonical maps to the enveloping algebra. -/
def blockMultiplication (f : L₁ →ₗ⁅R⁆ L) (g : L₂ →ₗ⁅R⁆ L) :
    UniversalEnvelopingAlgebra R L₁ ⊗[R] UniversalEnvelopingAlgebra R L₂ →ₗ[R]
      UniversalEnvelopingAlgebra R L :=
  (LinearMap.mul' R _).comp (TensorProduct.map (envelopingMap f).toLinearMap
    (envelopingMap g).toLinearMap)

@[simp] theorem blockMultiplication_tmul (f : L₁ →ₗ⁅R⁆ L) (g : L₂ →ₗ⁅R⁆ L)
    (x : UniversalEnvelopingAlgebra R L₁) (y : UniversalEnvelopingAlgebra R L₂) :
    blockMultiplication f g (x ⊗ₜ[R] y) = envelopingMap f x * envelopingMap g y := by
  simp [blockMultiplication]

variable (b₁ : Basis (Fin a) R L₁) (b₂ : Basis (Fin b) R L₂)
  (B : Basis (Fin (a+b)) R L)
  (f : L₁ →ₗ⁅R⁆ L) (g : L₂ →ₗ⁅R⁆ L)
  (h₁ : ∀ i, B (Fin.castAdd b i) = f (b₁ i))
  (h₂ : ∀ i, B (Fin.natAdd a i) = g (b₂ i))

/-- PBW's tensor equivalence, for a basis consisting of two consecutive blocks. -/
def blockPBWEquiv :
    UniversalEnvelopingAlgebra R L₁ ⊗[R] UniversalEnvelopingAlgebra R L₂ ≃ₗ[R]
      UniversalEnvelopingAlgebra R L :=
  ((orderedMonomialBasis b₁).tensorProduct (orderedMonomialBasis b₂)).equiv
    (orderedMonomialBasis B) (blockWordEquiv a b)

include h₁ in
theorem envelopingMap_word_left (u : List (Fin a)) :
    envelopingMap f (word b₁ u) = word B (u.map (Fin.castAdd b)) := by
  induction u with
  | nil => simp
  | cons i u ih => simp only [word_cons, List.map_cons, map_mul, envelopingMap_iota, ih, h₁]

include h₂ in
theorem envelopingMap_word_right (v : List (Fin b)) :
    envelopingMap g (word b₂ v) = word B (v.map (Fin.natAdd a)) := by
  induction v with
  | nil => simp
  | cons i v ih => simp only [word_cons, List.map_cons, map_mul, envelopingMap_iota, ih, h₂]

include h₁ h₂ in
/-- The PBW equivalence is the actual multiplication map. -/
theorem blockPBWEquiv_toLinearMap :
    (blockPBWEquiv b₁ b₂ B).toLinearMap = blockMultiplication f g := by
  apply ((orderedMonomialBasis b₁).tensorProduct (orderedMonomialBasis b₂)).ext
  rintro ⟨u,v⟩
  change blockPBWEquiv b₁ b₂ B
      (((orderedMonomialBasis b₁).tensorProduct (orderedMonomialBasis b₂)) (u,v)) = _
  rw [blockPBWEquiv, Basis.equiv_apply, blockWordEquiv_apply]
  simp only [orderedMonomialBasis_apply, Basis.tensorProduct_apply,
    blockMultiplication_tmul]
  rw [envelopingMap_word_left b₁ B f h₁, envelopingMap_word_right b₂ B g h₂]
  exact word_append B _ _

include h₁ h₂ in
@[simp] theorem blockPBWEquiv_tmul
    (x : UniversalEnvelopingAlgebra R L₁) (y : UniversalEnvelopingAlgebra R L₂) :
    blockPBWEquiv b₁ b₂ B (x ⊗ₜ[R] y) = envelopingMap f x * envelopingMap g y := by
  change (blockPBWEquiv b₁ b₂ B).toLinearMap _ = _
  rw [blockPBWEquiv_toLinearMap b₁ b₂ B f g h₁ h₂, blockMultiplication_tmul]

include h₁ h₂ in
/-- Compatibility with right multiplication by the second enveloping algebra. -/
theorem blockPBWEquiv_right_mul
    (x : UniversalEnvelopingAlgebra R L₁)
    (y z : UniversalEnvelopingAlgebra R L₂) :
    blockPBWEquiv b₁ b₂ B (x ⊗ₜ[R] (y*z)) =
      blockPBWEquiv b₁ b₂ B (x ⊗ₜ[R] y) * envelopingMap g z := by
  simp only [blockPBWEquiv_tmul b₁ b₂ B f g h₁ h₂, map_mul, mul_assoc]

end BGG.PBW

namespace BGG.PBW
open Module TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L L₁ L₂ : Type*} [CommRing R]
  [LieRing L] [LieAlgebra R L] [LieRing L₁] [LieAlgebra R L₁]
  [LieRing L₂] [LieAlgebra R L₂] {a b : ℕ}
  (b₁ : Basis (Fin a) R L₁) (b₂ : Basis (Fin b) R L₂)
  (e : (L₁ × L₂) ≃ₗ[R] L)
  (f : L₁ →ₗ⁅R⁆ L) (g : L₂ →ₗ⁅R⁆ L)
  (he : ∀ x y, e (x,y) = f x + g y)

/-- Concatenate finite bases along a specified linear direct-sum decomposition. -/
def directSumBasis : Basis (Fin (a+b)) R L :=
  ((b₁.prod b₂).map e).reindex finSumFinEquiv

include he in
theorem directSumBasis_left (i : Fin a) :
    directSumBasis b₁ b₂ e (Fin.castAdd b i) = f (b₁ i) := by
  simp [directSumBasis, he, Basis.prod_apply]

include he in
theorem directSumBasis_right (i : Fin b) :
    directSumBasis b₁ b₂ e (Fin.natAdd a i) = g (b₂ i) := by
  simp [directSumBasis, he, Basis.prod_apply]

/-- PBW factorization needs only a linear direct sum of two Lie subalgebras. -/
def directSumPBWEquiv :
    UniversalEnvelopingAlgebra R L₁ ⊗[R] UniversalEnvelopingAlgebra R L₂ ≃ₗ[R]
      UniversalEnvelopingAlgebra R L :=
  blockPBWEquiv b₁ b₂ (directSumBasis b₁ b₂ e)

include he in
@[simp] theorem directSumPBWEquiv_tmul
    (x : UniversalEnvelopingAlgebra R L₁) (y : UniversalEnvelopingAlgebra R L₂) :
    directSumPBWEquiv b₁ b₂ e (x ⊗ₜ[R] y) = envelopingMap f x * envelopingMap g y :=
  blockPBWEquiv_tmul b₁ b₂ _ f g
    (directSumBasis_left b₁ b₂ e f g he) (directSumBasis_right b₁ b₂ e f g he) x y

/-- Right multiplication on the second tensor factor. -/
def tensorRightMul (z : UniversalEnvelopingAlgebra R L₂) :
    UniversalEnvelopingAlgebra R L₁ ⊗[R] UniversalEnvelopingAlgebra R L₂ →ₗ[R]
      UniversalEnvelopingAlgebra R L₁ ⊗[R] UniversalEnvelopingAlgebra R L₂ :=
  TensorProduct.map LinearMap.id (LinearMap.mulRight R z)

include he in
/-- Right-module compatibility on every tensor, not just pure tensors. -/
theorem directSumPBWEquiv_right_mul
    (t : UniversalEnvelopingAlgebra R L₁ ⊗[R] UniversalEnvelopingAlgebra R L₂)
    (z : UniversalEnvelopingAlgebra R L₂) :
    directSumPBWEquiv b₁ b₂ e (tensorRightMul z t) =
      directSumPBWEquiv b₁ b₂ e t * envelopingMap g z := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [tensorRightMul, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.mulRight_apply, directSumPBWEquiv_tmul b₁ b₂ e f g he, map_mul, mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy, add_mul]

end BGG.PBW


namespace BGG.PBW
open Module TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L L₁ L₂ L₃ : Type*} [CommRing R]
  [LieRing L] [LieAlgebra R L] [LieRing L₁] [LieAlgebra R L₁]
  [LieRing L₂] [LieAlgebra R L₂] [LieRing L₃] [LieAlgebra R L₃]
  {a b c : ℕ}

theorem envelopingMap_word {I J : Type*} (b₁ : Basis I R L₁) (B : Basis J R L)
    (f : L₁ →ₗ⁅R⁆ L) (k : I → J) (h : ∀ i, B (k i) = f (b₁ i)) (w : List I) :
    envelopingMap f (word b₁ w) = word B (w.map k) := by
  induction w with
  | nil => simp
  | cons i w ih => simp only [word_cons, List.map_cons, map_mul, envelopingMap_iota, ih, h]

/-- Multiplication of three embedded enveloping algebras, in their prescribed order. -/
def tripleMultiplication (f : L₁ →ₗ⁅R⁆ L) (g : L₂ →ₗ⁅R⁆ L) (k : L₃ →ₗ⁅R⁆ L) :
    (UniversalEnvelopingAlgebra R L₁ ⊗[R] UniversalEnvelopingAlgebra R L₂) ⊗[R]
      UniversalEnvelopingAlgebra R L₃ →ₗ[R] UniversalEnvelopingAlgebra R L :=
  (LinearMap.mul' R _).comp
    (TensorProduct.map (blockMultiplication f g) (envelopingMap k).toLinearMap)

@[simp] theorem tripleMultiplication_tmul
    (f : L₁ →ₗ⁅R⁆ L) (g : L₂ →ₗ⁅R⁆ L) (k : L₃ →ₗ⁅R⁆ L)
    (x : UniversalEnvelopingAlgebra R L₁) (y : UniversalEnvelopingAlgebra R L₂)
    (z : UniversalEnvelopingAlgebra R L₃) :
    tripleMultiplication f g k ((x ⊗ₜ[R] y) ⊗ₜ[R] z) =
      envelopingMap f x * envelopingMap g y * envelopingMap k z := by
  simp [tripleMultiplication]

variable (b₁ : Basis (Fin a) R L₁) (b₂ : Basis (Fin b) R L₂) (b₃ : Basis (Fin c) R L₃)
  (B : Basis (Fin ((a+b)+c)) R L)
  (f : L₁ →ₗ⁅R⁆ L) (g : L₂ →ₗ⁅R⁆ L) (k : L₃ →ₗ⁅R⁆ L)
  (h₁ : ∀ i, B (Fin.castAdd c (Fin.castAdd b i)) = f (b₁ i))
  (h₂ : ∀ i, B (Fin.castAdd c (Fin.natAdd a i)) = g (b₂ i))
  (h₃ : ∀ i, B (Fin.natAdd (a+b) i) = k (b₃ i))

/-- The three-block PBW factorization. -/
def triplePBWEquiv :
    (UniversalEnvelopingAlgebra R L₁ ⊗[R] UniversalEnvelopingAlgebra R L₂) ⊗[R]
      UniversalEnvelopingAlgebra R L₃ ≃ₗ[R] UniversalEnvelopingAlgebra R L :=
  (((orderedMonomialBasis b₁).tensorProduct (orderedMonomialBasis b₂)).tensorProduct
    (orderedMonomialBasis b₃)).equiv (orderedMonomialBasis B)
      ((Equiv.prodCongr (blockWordEquiv a b) (Equiv.refl _)).trans (blockWordEquiv (a+b) c))

include h₁ h₂ h₃ in
theorem triplePBWEquiv_toLinearMap :
    (triplePBWEquiv b₁ b₂ b₃ B).toLinearMap = tripleMultiplication f g k := by
  apply (((orderedMonomialBasis b₁).tensorProduct (orderedMonomialBasis b₂)).tensorProduct
    (orderedMonomialBasis b₃)).ext
  rintro ⟨⟨u,v⟩,w⟩
  change triplePBWEquiv b₁ b₂ b₃ B
    ((((orderedMonomialBasis b₁).tensorProduct (orderedMonomialBasis b₂)).tensorProduct
      (orderedMonomialBasis b₃)) ((u,v),w)) = _
  rw [triplePBWEquiv, Basis.equiv_apply]
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, orderedMonomialBasis_apply, Basis.tensorProduct_apply,
    tripleMultiplication_tmul]
  rw [envelopingMap_word b₁ B f _ h₁, envelopingMap_word b₂ B g _ h₂,
    envelopingMap_word b₃ B k _ h₃]
  simp [blockWord, List.map_append, List.map_map, word_append, Function.comp_def, mul_assoc]

include h₁ h₂ h₃ in
@[simp] theorem triplePBWEquiv_tmul
    (x : UniversalEnvelopingAlgebra R L₁) (y : UniversalEnvelopingAlgebra R L₂)
    (z : UniversalEnvelopingAlgebra R L₃) :
    triplePBWEquiv b₁ b₂ b₃ B ((x ⊗ₜ[R] y) ⊗ₜ[R] z) =
      envelopingMap f x * envelopingMap g y * envelopingMap k z := by
  change (triplePBWEquiv b₁ b₂ b₃ B).toLinearMap _ = _
  rw [triplePBWEquiv_toLinearMap b₁ b₂ b₃ B f g k h₁ h₂ h₃,
    tripleMultiplication_tmul]

/-- Concatenate three finite bases along the triangular vector-space decomposition. -/
def tripleDirectSumBasis (e : ((L₁ × L₂) × L₃) ≃ₗ[R] L) :
    Basis (Fin ((a+b)+c)) R L :=
  (((((b₁.prod b₂).reindex finSumFinEquiv).prod b₃).map e).reindex finSumFinEquiv)

variable (e : ((L₁ × L₂) × L₃) ≃ₗ[R] L)
  (he : ∀ x y z, e ((x,y),z) = f x + g y + k z)

include he in
theorem tripleDirectSumBasis_left (i : Fin a) :
    tripleDirectSumBasis b₁ b₂ b₃ e (Fin.castAdd c (Fin.castAdd b i)) = f (b₁ i) := by
  simp [tripleDirectSumBasis, Basis.prod_apply, he]

include he in
theorem tripleDirectSumBasis_middle (i : Fin b) :
    tripleDirectSumBasis b₁ b₂ b₃ e (Fin.castAdd c (Fin.natAdd a i)) = g (b₂ i) := by
  simp [tripleDirectSumBasis, Basis.prod_apply, he]

include he in
theorem tripleDirectSumBasis_right (i : Fin c) :
    tripleDirectSumBasis b₁ b₂ b₃ e (Fin.natAdd (a+b) i) = k (b₃ i) := by
  simp [tripleDirectSumBasis, Basis.prod_apply, he]

/-- Multiplication is a linear isomorphism for a triangular direct-sum decomposition. -/
def tripleDirectSumPBWEquiv :
    (UniversalEnvelopingAlgebra R L₁ ⊗[R] UniversalEnvelopingAlgebra R L₂) ⊗[R]
      UniversalEnvelopingAlgebra R L₃ ≃ₗ[R] UniversalEnvelopingAlgebra R L :=
  triplePBWEquiv b₁ b₂ b₃ (tripleDirectSumBasis b₁ b₂ b₃ e)

include he in
@[simp] theorem tripleDirectSumPBWEquiv_tmul
    (x : UniversalEnvelopingAlgebra R L₁) (y : UniversalEnvelopingAlgebra R L₂)
    (z : UniversalEnvelopingAlgebra R L₃) :
    tripleDirectSumPBWEquiv b₁ b₂ b₃ e ((x ⊗ₜ[R] y) ⊗ₜ[R] z) =
      envelopingMap f x * envelopingMap g y * envelopingMap k z :=
  triplePBWEquiv_tmul b₁ b₂ b₃ _ f g k
    (tripleDirectSumBasis_left b₁ b₂ b₃ f g k e he)
    (tripleDirectSumBasis_middle b₁ b₂ b₃ f g k e he)
    (tripleDirectSumBasis_right b₁ b₂ b₃ f g k e he) x y z

end BGG.PBW




