import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Tactic

/-! Extract the summands in a fixed rank from a finite biproduct,
including empty ranks. The index type need not be small. -/
set_option Elab.async false
noncomputable section
namespace BGG.RankedBiproduct
open CategoryTheory CategoryTheory.Limits
open scoped Classical
variable {V : Type*} [Fintype V] {C : Type*} [Category C] [Preadditive C]
    [HasFiniteBiproducts C] (M : V → C) (h : V → ℕ)
local notation "ι₀" => biproduct.ι M
local notation "π₀" => biproduct.π M
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false


abbrev Level (h : V → ℕ) (n : ℕ) := {x : V // h x = n}

abbrev family (n : ℕ) (i : Level h n) := M i.val

abbrev term (n : ℕ) := ⨁ (family M h n)

def includeDegree (n : ℕ) : term M h n ⟶ (⨁ M) :=
  biproduct.desc fun i => ι₀ i.val

def projectDegree (n : ℕ) : (⨁ M) ⟶ term M h n :=
  biproduct.lift fun i => π₀ i.val

local notation "A" => term M h
local notation "j" => includeDegree M h
local notation "p" => projectDegree M h
local notation "ι₁" => fun n => biproduct.ι (family M h n)
local notation "π₁" => fun n => biproduct.π (family M h n)

theorem insert_leg {n : ℕ} (x : Level h n) : (ι₁) n x ≫ j n = ι₀ x.val :=
  biproduct.ι_desc _ _

theorem project_leg {n : ℕ} (x : Level h n) : p n ≫ (π₁) n x = π₀ x.val :=
  biproduct.lift_π _ _

theorem degree_retract (n : ℕ) : j n ≫ p n = 𝟙 (A n) := by
  apply biproduct.hom_ext' _ _
  intro x
  apply biproduct.hom_ext _ _
  intro y
  erw [← Category.assoc,insert_leg,Category.assoc,project_leg,Category.comp_id]
  by_cases he : x = y
  · subst y
    rw [biproduct.ι_π_self,biproduct.ι_π_self]
  · rw [biproduct.ι_π_ne _ (fun h => he (Subtype.ext h)),biproduct.ι_π_ne _ he]

theorem include_other (n : ℕ) (y : V) (hy : h y ≠ n) : j n ≫ π₀ y = 0 := by
  apply biproduct.hom_ext' _ _
  intro x
  have hn : x.val ≠ y := fun he => hy (he ▸ x.property)
  rw [← Category.assoc,insert_leg,biproduct.ι_π_ne _ hn,comp_zero]

theorem project_other (n : ℕ) (x : V) (hx : h x ≠ n) : ι₀ x ≫ p n = 0 := by
  apply biproduct.hom_ext _ _
  intro y
  have hn : x ≠ y.val := fun he => hx (he.symm ▸ y.property)
  rw [Category.assoc,project_leg,biproduct.ι_π_ne _ hn,zero_comp]

theorem supported_in (n : ℕ) (x : V) (hx : h x = n) :
    ι₀ x ≫ p n ≫ j n = ι₀ x := by
  change ι₀ (⟨x,hx⟩ : Level h n).val ≫ p n ≫ j n = _
  rw [← insert_leg,Category.assoc,← Category.assoc (j n),degree_retract,Category.id_comp]

theorem supported_out (n : ℕ) (y : V) (hy : h y = n) :
    p n ≫ j n ≫ π₀ y = π₀ y := by
  change p n ≫ j n ≫ π₀ (⟨y,hy⟩ : Level h n).val = _
  rw [← project_leg,← Category.assoc (j n),degree_retract,Category.id_comp]

theorem single_level (x : V) (hu : ∀ y, h y = h x → y = x) :
    Nonempty (term M h (h x) ≅ M x) := by
  let a : Level h (h x) := ⟨x,rfl⟩
  refine ⟨⟨(π₁) (h x) a,(ι₁) (h x) a,?_,biproduct.ι_π_self _ _⟩⟩
  apply biproduct.hom_ext _ _
  intro y
  have he : y = a := Subtype.ext (hu _ y.property)
  erw [he,Category.assoc,biproduct.ι_π_self,Category.comp_id,Category.id_comp]

end BGG.RankedBiproduct
