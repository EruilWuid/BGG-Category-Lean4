import BGG.Weight.BruhatMatching
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! A perfect matching with invertible upward paired maps makes the
total differential contractible. This calculation takes place in an
arbitrary preadditive category and works after applying a functor. -/
set_option Elab.async false
noncomputable section
namespace BGG.BruhatMatching
open CategoryTheory CategoryTheory.Limits
open scoped Classical
variable {V : Type*} [Fintype V] {h : V → ℕ} {E : V → V → Prop}
    (m : Matching h E) {C : Type*} [Category C] [Preadditive C]
    {M : V → C} {X : C} (i : ∀ x, M x ⟶ X) (p : ∀ x, X ⟶ M x)
    (d : X ⟶ X)
    (hi : ∀ x, up m x → IsIso (i x ≫ d ≫ p (m.pair x)))
    (hz : ∀ x y, ¬ E x y → i x ≫ d ≫ p y = 0)
local notation "t" => Matching.pair m
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000


def reverseEntry (hi : ∀ x, up m x → IsIso (i x ≫ d ≫ p (t x))) (x : V) : X ⟶ X :=
  if hx : up m x then
    letI := hi x hx
    p (t x) ≫ inv (i x ≫ d ≫ p (t x)) ≫ i x
  else 0

def homotopy (hi : ∀ x, up m x → IsIso (i x ≫ d ≫ p (t x))) : X ⟶ X :=
  ∑ x, reverseEntry m i p d hi x

include hz in
theorem forward_reverse {x : V} (hx : up m x) :
    i x ≫ d ≫ homotopy m i p d hi = i x := by
  rw [homotopy,Preadditive.comp_sum,Preadditive.comp_sum,Finset.sum_eq_single x]
  · let := hi x hx
    rw [reverseEntry,dite_eq_left hx,← Category.assoc d,← Category.assoc,
      ← Category.assoc,IsIso.hom_inv_id,Category.id_comp]
  · intro y _ hy
    rw [reverseEntry]
    split_ifs with h
    · have hne : ¬ E x (t y) := fun he => hy (m.invol.injective (m.mixed hx (down_paired m h) he))
      rw [← Category.assoc d,← Category.assoc,hz _ _ hne,zero_comp]
    · simp
  · simp

include hz in
theorem reverse_forward {x : V} (hx : up m x) :
    homotopy m i p d hi ≫ d ≫ p (t x) = p (t x) := by
  rw [homotopy,Preadditive.sum_comp,Finset.sum_eq_single x]
  · let := hi x hx
    rw [reverseEntry,dite_eq_left hx,Category.assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  · intro y _ hy
    rw [reverseEntry]
    split_ifs with h
    · have hne : ¬ E y (t x) := fun he => hy (m.invol.injective (m.mixed h (down_paired m hx) he).symm)
      rw [Category.assoc,Category.assoc,hz _ _ hne,comp_zero,comp_zero]
    · simp
  · simp

include hi hz in
theorem contractible (hs : ∑ x, p x ≫ i x = 𝟙 X) (hd : d ≫ d = 0) :
    ∃ k : X ⟶ X, d ≫ k + k ≫ d = 𝟙 X := by
  let k := homotopy m i p d hi
  let a := 𝟙 X - k ≫ d
  let b := 𝟙 X - d ≫ k
  have he : a ≫ (𝟙 X) ≫ b = 0 := by
    rw [← hs,Preadditive.sum_comp,Preadditive.comp_sum]
    apply Finset.sum_eq_zero
    intro x _
    rcases up_or_down m x with hx|hx
    · have hb : i x ≫ b = 0 := by
        rw [show b = 𝟙 X - d ≫ k from rfl,Preadditive.comp_sub,Category.comp_id,
          show i x ≫ d ≫ k = i x from forward_reverse m i p d hi hz hx,sub_self]
      rw [Category.assoc,hb,comp_zero,comp_zero]
    · have ha : a ≫ p x = 0 := by
        have h := reverse_forward m i p d hi hz (up_paired m hx)
        rw [m.invol] at h
        rw [show a = 𝟙 X - k ≫ d from rfl,Preadditive.sub_comp,Category.id_comp,
          Category.assoc,show k ≫ d ≫ p x = _ from h,sub_self]
      rw [Category.assoc,← Category.assoc a,ha,zero_comp]
  have hzero : (k ≫ d) ≫ d ≫ k = 0 := by rw [Category.assoc,← Category.assoc d,hd,zero_comp,comp_zero]
  dsimp only [a,b] at he
  rw [Category.id_comp,Preadditive.sub_comp,Category.id_comp,Preadditive.comp_sub,Category.comp_id,
    hzero,sub_zero,sub_eq_zero,sub_eq_iff_eq_add] at he
  exact ⟨k,(add_comm _ _).trans he.symm⟩

end BGG.BruhatMatching
