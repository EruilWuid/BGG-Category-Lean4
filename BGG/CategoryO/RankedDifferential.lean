import BGG.CategoryO.RankedBiproduct

/-! A rank-one increase of the total differential gives honest maps
of successive degree pieces. The inclusion and projection formulas
will extract primitives in the correct degree. -/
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
local notation "A" => term M h
local notation "j" => includeDegree M h
local notation "p" => projectDegree M h
local notation "ι₁" => fun n => biproduct.ι (family M h n)
local notation "π₁" => fun n => biproduct.π (family M h n)
variable (D : (⨁ M) ⟶ (⨁ M)) (hd : ∀ x y, h y ≠ h x + 1 → biproduct.ι M x ≫ D ≫ biproduct.π M y = 0)


def differential (n : ℕ) : A n ⟶ A (n+1) := j n ≫ D ≫ p (n+1)

local notation "d" => differential M h D

theorem entry {n : ℕ} (x : Level h n) (y : Level h (n+1)) :
    (ι₁) n x ≫ d n ≫ (π₁) (n+1) y = ι₀ x.val ≫ D ≫ π₀ y.val := by
  simp only [differential,Category.assoc,project_leg]
  rw [← Category.assoc,insert_leg]

include hd

theorem insert_output (n : ℕ) : d n ≫ j (n+1) = j n ≫ D := by
  apply biproduct.hom_ext _ _
  intro y
  by_cases hy : h y = n+1
  · simp only [differential,Category.assoc,supported_out M h (n+1) y hy]
  · rw [Category.assoc,include_other M h (n+1) y hy,comp_zero]
    symm
    apply biproduct.hom_ext' _ _
    intro x
    rw [comp_zero,Category.assoc (j n),← Category.assoc,insert_leg]
    exact hd x.val y (by rw [x.property];exact hy)

theorem project_input (n : ℕ) : p n ≫ d n = D ≫ p (n+1) := by
  apply biproduct.hom_ext' _ _
  intro x
  by_cases hx : h x = n
  · rw [differential,← Category.assoc (p n) (j n),← Category.assoc,supported_in M h n x hx]
  · rw [← Category.assoc,project_other M h n x hx,zero_comp]
    symm
    apply biproduct.hom_ext _ _
    intro y
    rw [zero_comp,Category.assoc,Category.assoc,project_leg]
    exact hd x y.val (by rw [y.property];omega)

theorem project_zero : D ≫ p 0 = 0 := by
  apply biproduct.hom_ext' _ _
  intro x
  apply biproduct.hom_ext _ _
  intro y
  rw [comp_zero,zero_comp,Category.assoc,Category.assoc,project_leg]
  exact hd x y.val (by rw [y.property];omega)

theorem above_last (n : ℕ) (hb : ∀ x, h x ≤ n) : j n ≫ D = 0 := by
  apply biproduct.hom_ext' _ _
  intro x
  apply biproduct.hom_ext _ _
  intro y
  rw [comp_zero,zero_comp,← Category.assoc _ (j n),insert_leg,Category.assoc]
  exact hd x.val y (by rw [x.property];exact (Nat.ne_of_lt (Nat.lt_succ_of_le (hb y))))

theorem squared (hs : D ≫ D = 0) (n : ℕ) : d n ≫ d (n+1) = 0 := by
  suffices d n ≫ d (n+1) ≫ j (n+2) ≫ p (n+2) = 0 by
    simpa only [degree_retract,Category.comp_id] using this
  rw [← Category.assoc (d (n+1)),insert_output M h D hd (n+1),
    Category.assoc,← Category.assoc,insert_output M h D hd n,Category.assoc,← Category.assoc D,
    hs,zero_comp,comp_zero]

end BGG.RankedBiproduct
