import BGG.Enveloping.Action
import BGG.Enveloping.PBW.Spanning
import Mathlib.Data.List.Sort

namespace BGG.PBW
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L I : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The product of basis generators indexed by a list. -/
noncomputable def word (b : Basis I R L) (w : List I) : UniversalEnvelopingAlgebra R L :=
  (w.map fun i => UniversalEnvelopingAlgebra.ι R (b i)).prod

@[simp] theorem word_nil (b : Basis I R L) : word b [] = 1 := rfl
@[simp] theorem word_cons (b : Basis I R L) (i : I) (w : List I) :
    word b (i :: w) = UniversalEnvelopingAlgebra.ι R (b i) * word b w := rfl
@[simp] theorem word_append (b : Basis I R L) (v w : List I) :
    word b (v ++ w) = word b v * word b w := by simp [word, List.prod_append]

/-- A linear map sends every vector into a submodule if it sends every basis vector there. -/
theorem basis_map_mem (b : Basis I R L) {M : Type*} [AddCommGroup M] [Module R M]
    (f : L →ₗ[R] M) (S : Submodule R M) (h : ∀ i, f (b i) ∈ S) (x : L) : f x ∈ S := by
  have hx : x ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i
  | zero => simp
  | add x y _ _ hx hy => simpa using S.add_mem hx hy
  | smul r x _ hx => simpa using S.smul_mem r hx

/-- Unordered products of basis generators span the enveloping algebra. -/
theorem span_word (b : Basis I R L) :
    Submodule.span R (Set.range (word b)) = ⊤ := by
  let S := Submodule.span R (Set.range (word b))
  have hw (w : List I) : word b w ∈ S := Submodule.subset_span ⟨w, rfl⟩
  have hmul (x y : UniversalEnvelopingAlgebra R L) (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨v, rfl⟩ := hy; simpa using hw (u ++ v)
      | zero => simp
      | add x y _ _ hx hy => simpa [mul_add] using S.add_mem hx hy
      | smul r x _ hx => simpa [mul_smul_comm] using S.smul_mem r hx
    | zero => simp
    | add x y _ _ hx hy => simpa [add_mul] using S.add_mem hx hy
    | smul r x _ hx => simpa [smul_mul_assoc] using S.smul_mem r hx
  apply top_unique
  intro x _
  apply BGG.enveloping_induction (C := fun x => x ∈ S) ?_ ?_ hmul ?_ x
  · intro r
    simpa only [word_nil, Algebra.smul_def, mul_one] using S.smul_mem r (hw [])
  · intro x
    exact basis_map_mem b (UniversalEnvelopingAlgebra.ι R).toLinearMap S
      (fun i => by simpa using hw [i]) x
  · exact fun _ _ => S.add_mem


/-- Replacing a Lie element in a word by its basis expansion lowers a commutator term's length. -/
theorem context_mem_of_short (b : Basis I R L) (S : Submodule R (UniversalEnvelopingAlgebra R L))
    (n : ℕ) (hshort : ∀ w : List I, w.length < n → word b w ∈ S)
    (p q : List I) (hlen : p.length + q.length + 1 < n) (x : L) :
    word b p * UniversalEnvelopingAlgebra.ι R x * word b q ∈ S := by
  let f : L →ₗ[R] UniversalEnvelopingAlgebra R L :=
    { toFun := fun x => word b p * UniversalEnvelopingAlgebra.ι R x * word b q
      map_add' := by intros; simp [mul_add, add_mul]
      map_smul' := by intros; simp }
  apply basis_map_mem b f S ?_ x
  intro i
  have hi := hshort (p ++ i :: q) (by simpa [List.length_append, Nat.add_assoc] using hlen)
  simpa [f, mul_assoc] using hi

/-- Permuting a word changes it only by shorter-word terms. No confluence is needed here. -/
theorem perm_sub_mem (b : Basis I R L) (S : Submodule R (UniversalEnvelopingAlgebra R L))
    (n : ℕ) (hshort : ∀ w : List I, w.length < n → word b w ∈ S)
    {u v : List I} (h : u.Perm v) (p : List I) (hlen : p.length + u.length ≤ n) :
    word b (p ++ u) - word b (p ++ v) ∈ S := by
  induction h generalizing p with
  | nil => simp
  | @cons i u v h ih =>
    have hi := ih (p ++ [i]) (by simp only [List.length_append, List.length_cons, List.length_nil] at *; omega)
    simpa [List.append_assoc] using hi
  | swap i j l =>
    have hc := context_mem_of_short b S n hshort p l (by simp only [List.length_cons] at hlen; omega) ⁅b j, b i⁆
    have hs := swap_context (word b p) (word b l) (b j) (b i)
    have he : word b (p ++ j :: i :: l) - word b (p ++ i :: j :: l) =
        word b p * UniversalEnvelopingAlgebra.ι R ⁅b j, b i⁆ * word b l := by
      simpa only [word_append, word_cons, mul_assoc] using
        (sub_eq_iff_eq_add.mpr (hs.trans (add_comm _ _)))
    rw [he]
    exact hc
  | @trans u v w huv hvw ihu ihv =>
    have hu := ihu p hlen
    have hv := ihv p (by simpa only [← huv.length_eq] using hlen)
    simpa only [sub_add_sub_cancel] using S.add_mem hu hv

/-- The span of nondecreasing words, the spanning half of PBW. -/
noncomputable def orderedSpan [LinearOrder I] (b : Basis I R L) :
    Submodule R (UniversalEnvelopingAlgebra R L) :=
  Submodule.span R {x | ∃ w : List I, w.SortedLE ∧ word b w = x}

/-- Every word is a linear combination of ordered words. This does not assert independence. -/
theorem word_mem_orderedSpan [LinearOrder I] (b : Basis I R L) (w : List I) :
    word b w ∈ orderedSpan b := by
  have h : ∀ n : ℕ, ∀ w : List I, w.length = n → word b w ∈ orderedSpan b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hw
      have hshort : ∀ v : List I, v.length < n → word b v ∈ orderedSpan b :=
        fun v hv => ih v.length hv v rfl
      have hd := perm_sub_mem b (orderedSpan b) n hshort
        (List.mergeSort_perm w (· ≤ ·)).symm [] (by simp [hw])
      have hs : word b (w.mergeSort (· ≤ ·)) ∈ orderedSpan b :=
        Submodule.subset_span ⟨_, List.sortedLE_mergeSort, rfl⟩
      simpa using (orderedSpan b).add_mem hd hs
  exact h w.length w rfl

/-- Ordered basis monomials span, over any commutative ring and for any linearly ordered basis. -/
theorem orderedSpan_eq_top [LinearOrder I] (b : Basis I R L) : orderedSpan b = ⊤ := by
  apply top_unique
  rw [← span_word b]
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  exact word_mem_orderedSpan b w
end BGG.PBW


