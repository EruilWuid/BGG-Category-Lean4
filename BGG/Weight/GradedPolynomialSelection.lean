import BGG.Weight.GradedPolynomialGradient

/-! Choose finitely many positive-degree homogeneous elements whose
first derivatives modulo the augmentation ideal give a basis of all
such derivative vectors. The selection can be made degree by degree. -/
set_option Elab.async false
noncomputable section
namespace BGG.GradedPolynomialExtension
open Module MvPolynomial
open scoped Classical
variable {K σ ι : Type*} [Field K] {A : Subalgebra K (MvPolynomial σ K)}
local notation "P" => MvPolynomial σ K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable (E : Data A ι)


structure Selection (E : Data A ι) (J : Type*) [Fintype J] where
  poly : J → P
  degree : J → ℕ
  positive : ∀ j, 0 < degree j
  homogeneous : ∀ j, (poly j).IsHomogeneous (degree j)
  mem : ∀ j, poly j ∈ A
  independent : LinearIndependent K (fun j => gradient E (poly j))
  span : ∀ n, 0 < n → ∀ p : P, p ∈ A → p.IsHomogeneous n →
    gradient E p ∈ Submodule.span K (Set.range (fun j => gradient E (poly j)))

theorem exists_selection [Fintype σ] [Fintype ι] :
    ∃ n : ℕ, Nonempty (Selection E (Fin n)) := by
  let D := {p : ℕ × (P) // 0 < p.1 ∧ p.2.IsHomogeneous p.1 ∧ p.2 ∈ A}
  let f := fun p : D => gradient E p.val.2
  obtain ⟨J,a,_,he,hi⟩ := exists_linearIndependent' K f
  let : Finite J := hi.finite
  let : Fintype J := Fintype.ofFinite _
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J,⟨{
    poly := fun j => (a (e j)).val.2
    degree := fun j => (a (e j)).val.1
    positive := fun j => (a (e j)).property.1
    homogeneous := fun j => (a (e j)).property.2.1
    mem := fun j => (a (e j)).property.2.2
    independent := hi.comp _ e.injective
    span := ?_ }⟩⟩
  intro n hn p ha hp
  change gradient E p ∈ Submodule.span K (Set.range ((f ∘ a) ∘ e))
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ,he]
  exact Submodule.subset_span ⟨⟨(n,p),hn,hp,ha⟩,rfl⟩

variable {E} {J : Type*} [Fintype J] (s : Selection E J) [Fintype ι]

theorem select_degree {p : P} {n : ℕ} (hn : 0 < n) (ha : p ∈ A) (hp : p.IsHomogeneous n) :
    ∃ c : J → K, (∀ j, c j ≠ 0 → s.degree j = n) ∧
      ∑ j, c j • gradient E (s.poly j) = gradient E p := by
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (s.span n hn p ha hp)
  let c := fun j => if s.degree j = n then b j else 0
  refine ⟨c,fun j hj => by by_contra he; exact hj (ite_eq_right he),?_⟩
  funext t
  obtain ⟨k,i⟩ := t
  by_cases hi : E.degree i + 1 = n
  · rw [← hb,Finset.sum_apply,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : s.degree j = n
    · rw [show c j = b j from ite_eq_left hj]
    · have h₀ := gradient_support E (s.homogeneous j) (s.positive j) k i (by omega)
      rw [Pi.smul_apply,Pi.smul_apply,h₀,smul_zero,smul_zero]
  · rw [Finset.sum_apply,gradient_support E hp hn k i hi]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : s.degree j = n
    · rw [Pi.smul_apply,gradient_support E (s.homogeneous j) (s.positive j) k i (by omega),smul_zero]
    · rw [show c j = 0 from ite_eq_right hj,zero_smul,Pi.zero_apply]

end BGG.GradedPolynomialExtension
