import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic

/-! A graded subalgebra over which a polynomial ring has a finite
homogeneous basis. This file records the degree of each coordinate. -/
set_option Elab.async false
noncomputable section
namespace BGG.GradedPolynomialExtension
open Module MvPolynomial
open scoped Classical
variable {K σ ι : Type*} [Field K] {A : Subalgebra K (MvPolynomial σ K)}
local notation "P" => MvPolynomial σ K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000


structure Data (A : Subalgebra K (MvPolynomial σ K)) (ι : Type*) where
  basis : Basis ι A (P)
  degree : ι → ℕ
  first : ι
  unit : basis first = 1
  first_degree : degree first = 0
  homogeneous : ∀ i, (basis i).IsHomogeneous (degree i)
  closed : ∀ d p, p ∈ A → homogeneousComponent d p ∈ A

variable (E : Data A ι)

def coefficient (i : ι) : (P) →ₗ[K] (P) :=
  A.val.toLinearMap.comp ((E.basis.coord i).restrictScalars K)

theorem coefficient_mem (i : ι) (p : P) : coefficient E i p ∈ A :=
  (E.basis.repr p i).property

theorem coefficient_factor (i : ι) (r : A) (p : P) :
    coefficient E i (r.val * p) = r.val * coefficient E i p :=
  congrArg Subtype.val ((E.basis.coord i).map_smul r p)

theorem coefficient_first (p : P) (hp : p ∈ A) : coefficient E E.first p = p := by
  let r : A := ⟨p,hp⟩
  have he : E.basis.coord E.first (r • E.basis E.first) = r := by
    rw [map_smul,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same,smul_eq_mul,mul_one]
  rw [E.unit,show r • (1:P) = p from mul_one p] at he
  exact congrArg Subtype.val he

theorem component_mul {d : ℕ} {p : P} (hp : p.IsHomogeneous d) (r : P) (n : ℕ) :
    homogeneousComponent n (r*p) =
      (if d ≤ n then homogeneousComponent (n-d) r else 0)*p := by
  induction r using MvPolynomial.induction_on' with
  | monomial a x =>
    have hh := isHomogeneous_monomial x (rfl : a.degree = a.degree)
    rw [homogeneousComponent_of_mem (hh.mul hp),homogeneousComponent_of_mem hh]
    split_ifs <;> first | omega | simp
  | add r t hr ht =>
    rw [add_mul,map_add,hr,ht,map_add]
    split_ifs <;> simp [add_mul]

variable [Fintype ι]

theorem expand (p : P) : ∑ i, coefficient E i p * E.basis i = p :=
  E.basis.sum_repr p

theorem coefficient_component (n : ℕ) (p : P) (i : ι) :
    coefficient E i (homogeneousComponent n p) =
      if E.degree i ≤ n then homogeneousComponent (n-E.degree i) (coefficient E i p) else 0 := by
  let b (j : ι) : A :=
    if E.degree j ≤ n then
      ⟨homogeneousComponent (n-E.degree j) (coefficient E j p),
        E.closed _ _ (coefficient_mem E j p)⟩ else 0
  have he : homogeneousComponent n p = ∑ j, b j • E.basis j := by
    rw [← congrArg (homogeneousComponent n) (expand E p)]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [component_mul (E.homogeneous j)]
    simp only [b]
    split_ifs <;> rfl
  have hc := congrArg (E.basis.coord i) he
  rw [map_sum,Finset.sum_eq_single i] at hc
  · have h1 : E.basis.coord i (E.basis i) = 1 := by
      rw [Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same]
    rw [map_smul,h1,smul_eq_mul,mul_one] at hc
    change (E.basis.coord i (homogeneousComponent n p)).val = _
    rw [hc]
    dsimp only [b]
    split_ifs <;> rfl
  · intro j _ hj
    rw [map_smul,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_of_ne (Ne.symm hj),smul_zero]
  · simp

theorem coefficient_grade {n : ℕ} {p : P} (hp : p.IsHomogeneous n) (i : ι) :
    (coefficient E i p).IsHomogeneous (n-E.degree i) ∧
      (coefficient E i p ≠ 0 → E.degree i ≤ n) := by
  have he := coefficient_component E n p i
  rw [homogeneousComponent_eq_self hp] at he
  split at he
  · rename_i hd
    exact ⟨he.symm ▸ homogeneousComponent_isHomogeneous _ _,fun _ => hd⟩
  · exact ⟨he.symm ▸ isHomogeneous_zero _ _ _,fun hn => (hn he).elim⟩

end BGG.GradedPolynomialExtension
