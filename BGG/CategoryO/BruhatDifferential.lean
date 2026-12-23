import BGG.CategoryO.BruhatContraction
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! A signed differential from compatible embeddings into a common
object. A wall functor turning the matched arrows into isomorphisms
makes the differential contractible. -/
set_option Elab.async false
noncomputable section
namespace BGG.BruhatMatching
open CategoryTheory CategoryTheory.Limits
open scoped Classical
variable {V K : Type*} [Fintype V] [Field K]
  {C : Type*} [Category C] [Preadditive C] (M : V → C) [HasBiproduct M]
local notation "i" => biproduct.ι M
local notation "p" => biproduct.π M
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable (f : ∀ x y, M x ⟶ M y)

def totalMap : (⨁ M) ⟶ (⨁ M) :=
  biproduct.desc fun x => biproduct.lift fun y => f x y

omit [Fintype V] in
theorem total_component (x y : V) :
    i x ≫ totalMap M f ≫ p y = f x y := by
  rw [totalMap,← Category.assoc,biproduct.ι_desc,biproduct.lift_π]

theorem total_squared_component (x y : V) :
    i x ≫ (totalMap M f ≫ totalMap M f) ≫ p y = ∑ z, f x z ≫ f z y := by
  have ht : ∑ z, p z ≫ i z = 𝟙 (⨁ M) := IsBilimit.total (biproduct.isBilimit M)
  let a := i x ≫ totalMap M f
  let b := totalMap M f ≫ p y
  calc
    _ = a ≫ (∑ z, p z ≫ i z) ≫ b := by rw [ht,Category.id_comp];simp only [a,b,Category.assoc]
    _ = _ := by
      rw [Preadditive.sum_comp,Preadditive.comp_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [← total_component M f x z,← total_component M f z y]
      simp only [a,b,Category.assoc]

theorem signed_square [Linear K C] {Z : C} (j : ∀ x, M x ⟶ Z) [∀ x, Mono (j x)]
    (a : V → V → K) (ha : SquareZero a)
    (hf : ∀ x y, f x y ≫ j y = a x y • j x) :
    totalMap M f ≫ totalMap M f = 0 := by
  apply biproduct.hom_ext' _ _
  intro x
  apply biproduct.hom_ext _ _
  intro y
  rw [Category.assoc,total_squared_component,comp_zero,zero_comp]
  apply (cancel_mono (j y)).mp
  rw [Preadditive.sum_comp,zero_comp]
  calc
    _ = ∑ z, (a x z * a z y) • j x := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Category.assoc,hf,Linear.comp_smul,hf,smul_smul,mul_comm]
    _ = _ := by rw [← Finset.sum_smul,ha,zero_smul]

theorem mapped_contraction {h : V → ℕ} {E : V → V → Prop} (m : Matching h E)
    {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (hd : totalMap M f ≫ totalMap M f = 0)
    (hz : ∀ x y, ¬ E x y → f x y = 0)
    (hi : ∀ x, up m x → IsIso (F.map (f x (m.pair x)))) :
    ∃ k, F.map (totalMap M f) ≫ k + k ≫ F.map (totalMap M f) = 𝟙 _ := by
  apply contractible m (M:=fun x => F.obj (M x))
    (fun x => F.map (i x)) (fun x => F.map (p x)) (F.map (totalMap M f))
  · intro x hx
    rw [← F.map_comp,← F.map_comp,total_component]
    exact hi x hx
  · intro x y he
    rw [← F.map_comp,← F.map_comp,total_component,hz _ _ he,F.map_zero]
  · have ht : ∑ z, p z ≫ i z = 𝟙 (⨁ M) := IsBilimit.total (biproduct.isBilimit M)
    have he := congrArg (fun z => F.map z) ht
    simpa only [F.map_sum,F.map_comp,F.map_id] using he
  · rw [← F.map_comp,hd,F.map_zero]

end BGG.BruhatMatching
