import Mathlib.Data.Finsupp.Weight
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! Graded enumeration of a family of weighted monomials, with a
finite set of basis-vector shifts. Removing a variable is implemented
by the literal zero and positive exponent alternatives. -/
set_option Elab.async false
noncomputable section
namespace BGG.WeightedMonomials
open scoped Classical
variable {J ι : Type*} (d : J → ℕ) (l : ι → ℕ)
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

abbrev Slice (s : Finset J) (n : ℕ) :=
  {p : (J →₀ ℕ) × ι // p.1.support ⊆ s ∧ Finsupp.weight d p.1 + l p.2 = n}

theorem finite_slice [Finite J] [Finite ι] (hd : ∀ j, 0 < d j) (s : Finset J) (n : ℕ) :
    Finite (Slice d l s n) := by
  let S := {a : J →₀ ℕ // Finsupp.weight d a ≤ n}
  let : Finite S := (Finsupp.finite_of_nat_weight_le d (fun j => (hd j).ne') n).to_subtype
  let f : Slice d l s n → S × ι := fun p =>
    (⟨p.val.1,le_trans (Nat.le_add_right _ _) p.property.2.le⟩,p.val.2)
  apply Finite.of_injective f
  intro x y he
  exact Subtype.ext (Prod.ext (congrArg (fun z => z.1.val) he) (congrArg (fun z : S × ι => z.2) he))

theorem empty_slice (n : ℕ) :
    Nat.card (Slice d l ∅ n) = Nat.card {i // l i = n} := by
  have hz (p : Slice d l ∅ n) : p.val.1 = 0 :=
    Finsupp.support_eq_empty.mp (Finset.subset_empty.mp p.property.1)
  apply Nat.card_congr
  refine {
    toFun := fun p => ⟨p.val.2,by simpa only [hz p,map_zero,zero_add] using p.property.2⟩
    invFun := fun i => ⟨(0,i.val),by simp [i.property]⟩
    left_inv := fun p => Subtype.ext (Prod.ext (hz p).symm rfl)
    right_inv := fun _ => rfl }

variable (s : Finset J) (j : J) (hj : j ∉ s) (n : ℕ)

include hj in
theorem zero_exponent (p : Slice d l s n) : p.val.1 j = 0 :=
  Finsupp.notMem_support_iff.mp fun h => hj (p.property.1 h)

def addExponent : Slice d l (insert j s) n → Slice d l (insert j s) (n+d j) :=
  fun p => ⟨(p.val.1 + Finsupp.single j 1,p.val.2),by
    constructor
    · intro k hk
      by_cases he : k = j
      · rw [he];simp
      · apply p.property.1
        rw [Finsupp.mem_support_iff] at hk ⊢
        simpa only [Finsupp.add_apply,Finsupp.single_eq_of_ne he,add_zero] using hk
    · dsimp only
      rw [map_add,Finsupp.weight_single,one_smul,add_right_comm,p.property.2]⟩

def extend : Slice d l s n → Slice d l (insert j s) n :=
  fun p => ⟨p.val,p.property.1.trans (Finset.subset_insert _ _),p.property.2⟩

theorem zero_exponent_lift (p : Slice d l (insert j s) n) (he : p.val.1 j = 0) :
    ∃ a : Slice d l s n, extend d l s j n a = p := by
  refine ⟨⟨p.val,?_,p.property.2⟩,rfl⟩
  intro k hk
  exact (Finset.mem_insert.mp (p.property.1 hk)).resolve_left fun e =>
    (Finsupp.mem_support_iff.mp hk) (e.symm ▸ he)

theorem subtract_exponent (p : Slice d l (insert j s) n) (he : p.val.1 j ≠ 0) :
    ∃ a : J →₀ ℕ, a.support ⊆ insert j s ∧
      a + Finsupp.single j 1 = p.val.1 ∧ Finsupp.weight d a + l p.val.2 + d j = n := by
  let a := p.val.1 - Finsupp.single j 1
  have ha : a + Finsupp.single j 1 = p.val.1 := Finsupp.sub_add_single_one_cancel he
  refine ⟨a,?_,ha,?_⟩
  · intro k hk
    apply p.property.1
    rw [Finsupp.mem_support_iff] at hk ⊢
    intro hz
    apply hk
    simp [a,Finsupp.tsub_apply,hz]
  · have ht := p.property.2
    rw [← ha,map_add,Finsupp.weight_single,one_smul,add_right_comm] at ht
    exact ht

end BGG.WeightedMonomials
