import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
namespace BGG.FilteredExactness

variable {R A B C : Type*} [Ring R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

structure Filtration (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] where
  level : ℕ → Submodule R M
  increasing : Monotone level
  exhaustive : ∀ x : M, ∃ n, x ∈ level n

def previous (F : Filtration R A) : ℕ → Submodule R A
  | 0 => ⊥
  | n+1 => F.level n

def lower (F : Filtration R A) (n : ℕ) : Submodule R (F.level n) :=
  (previous F n).comap (F.level n).subtype

abbrev Graded (F : Filtration R A) (n : ℕ) := F.level n ⧸ lower F n

def Preserves (F : Filtration R A) (G : Filtration R B) (f : A →ₗ[R] B) :=
  ∀ n x, x ∈ F.level n → f x ∈ G.level n

def gradedMap {F : Filtration R A} {G : Filtration R B} (f : A →ₗ[R] B)
    (hf : Preserves F G f) (n : ℕ) : Graded F n →ₗ[R] Graded G n :=
  (lower F n).mapQ (lower G n) (f.restrict (hf n)) (by
    intro x hx
    change f (x : A) ∈ previous G n
    change (x : A) ∈ previous F n at hx
    cases n with
    | zero =>
      change (x : A) = 0 at hx
      change f (x : A) = 0
      rw [hx, map_zero]
    | succ n => exact hf n x hx)

theorem exact_of_graded {F : Filtration R A} {G : Filtration R B} {H : Filtration R C}
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hf : Preserves F G f) (hg : Preserves G H g)
    (hc : g.comp f = 0)
    (he : ∀ n, Function.Exact (gradedMap f hf n) (gradedMap g hg n)) :
    Function.Exact f g := by
  have liftStep (n : ℕ) (y : B) (hy : y ∈ G.level n) (hz : g y = 0) :
      ∃ a : A, y - f a ∈ previous G n := by
    let q : Graded G n := (lower G n).mkQ ⟨y, hy⟩
    have hq : gradedMap g hg n q = 0 := by
      apply (Submodule.Quotient.mk_eq_zero _).2
      change g y ∈ previous H n
      rw [hz]
      exact Submodule.zero_mem _
    obtain ⟨z, h⟩ := (he n q).mp hq
    obtain ⟨a, rfl⟩ := (lower F n).mkQ_surjective z
    refine ⟨a, ?_⟩
    exact (Submodule.Quotient.eq (lower G n)).mp h.symm
  intro y
  constructor
  · intro hy
    obtain ⟨n, hn⟩ := G.exhaustive y
    induction n generalizing y with
    | zero =>
      obtain ⟨a, ha⟩ := liftStep 0 y hn hy
      change y - f a = 0 at ha
      exact ⟨a, (sub_eq_zero.mp ha).symm⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := liftStep (n+1) y hn hy
      have hz : g (y - f a) = 0 := by
        rw [map_sub, hy, show g (f a) = 0 from DFunLike.congr_fun hc a, sub_zero]
      obtain ⟨b, hb⟩ := ih (y - f a) hz ha
      exact ⟨b+a, by rw [map_add, hb, sub_add_cancel]⟩
  · rintro ⟨a, rfl⟩
    exact DFunLike.congr_fun hc a

end BGG.FilteredExactness
