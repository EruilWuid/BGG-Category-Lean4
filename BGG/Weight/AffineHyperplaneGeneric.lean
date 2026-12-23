import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic

/-! Generic segments for a finite family of actual affine hyperplanes.
The hypotheses distinguish zero sets, not merely affine functions. -/
noncomputable section
namespace BGG.Weight.AffineHyperplane
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonzero affine functional cannot vanish on an open set. -/
theorem dense_nonzero (f : E →ᵃ[ℝ] ℝ) (hf : f ≠ 0) : Dense {x | f x ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU hne
  by_contra h
  apply hf
  apply AffineMap.ext_on (hU.affineSpan_eq_top hne)
  intro x hx
  change f x = 0
  by_contra hx0
  exact h ⟨x, hx, hx0⟩

/-- Avoid finitely many nonzero continuous affine functionals inside any nonempty open set. -/
theorem exists_avoid_finset {ι : Type*} (s : Finset ι) (f : ι → E →ᵃ[ℝ] ℝ)
    (hf : ∀ i ∈ s, f i ≠ 0) (hc : ∀ i ∈ s, Continuous (f i))
    (U : Set E) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, ∀ i ∈ s, f i y ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, hy, fun i hi => by simpa using hi⟩
  | @insert a s ha ih =>
    have hopen : IsOpen (U ∩ {x | f a x ≠ 0}) :=
      hU.inter (isOpen_ne_fun (hc a (Finset.mem_insert_self _ _)) continuous_const)
    have hn : (U ∩ {x | f a x ≠ 0}).Nonempty :=
      (dense_nonzero (f a) (hf a (Finset.mem_insert_self _ _))).inter_open_nonempty U hU hne
    obtain ⟨y, hy, hyf⟩ := ih
      (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hc i (Finset.mem_insert_of_mem hi)) _ hopen hn
    refine ⟨y, hy.1, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hy.2
    · exact hyf i hi

/-- The endpoint equation for a segment meeting two walls at the same parameter. -/
def crossDifference (f g : E →ᵃ[ℝ] ℝ) (x : E) : E →ᵃ[ℝ] ℝ :=
  f x • g - g x • f

@[simp] theorem crossDifference_apply (f g : E →ᵃ[ℝ] ℝ) (x y : E) :
    crossDifference f g x y = f x * g y - g x * f y := rfl

/-- Different geometric zero hyperplanes give a nonzero endpoint equation. -/
theorem crossDifference_ne_zero (f g : E →ᵃ[ℝ] ℝ) (x : E)
    (hf : f x ≠ 0) (hg : g x ≠ 0)
    (hne : {y | f y = 0} ≠ {y | g y = 0}) : crossDifference f g x ≠ 0 := by
  intro he
  apply hne
  ext y
  have hy := congrArg (fun a : E →ᵃ[ℝ] ℝ => a y) he
  change f x * g y - g x * f y = 0 at hy
  constructor
  · intro hfy
    change f y = 0 at hfy
    have hz : f x * g y = 0 := by simpa [hfy] using hy
    exact (mul_eq_zero.mp hz).resolve_left hf
  · intro hgy
    change g y = 0 at hgy
    have hz : g x * f y = 0 := by simpa [hgy] using hy
    exact (mul_eq_zero.mp hz).resolve_left hg

/-- An endpoint off the cross equation prevents simultaneous wall crossings. -/
theorem not_simultaneous_crossing (f g : E →ᵃ[ℝ] ℝ) (x y : E)
    (hf : f x ≠ 0) (hxy : crossDifference f g x y ≠ 0) (t : ℝ) :
    ¬ (f (AffineMap.lineMap x y t) = 0 ∧ g (AffineMap.lineMap x y t) = 0) := by
  rintro ⟨htf, htg⟩
  have ht : t ≠ 0 := by
    intro ht
    subst t
    apply hf
    simpa using htf
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring] at htf htg
  have he : t * (f x * g y - g x * f y) = 0 := by
    linear_combination f x * htg - g x * htf
  exact hxy ((mul_eq_zero.mp he).resolve_left ht)

/-- A regular endpoint can be chosen in any prescribed open set so all crossings are simple.
No condition is imposed on distinct presentations of the same geometric wall. -/
theorem exists_generic_endpoint {ι : Type*} [Fintype ι]
    (f : ι → E →ᵃ[ℝ] ℝ) (hc : ∀ i, Continuous (f i)) (x : E)
    (hx : ∀ i, f i x ≠ 0) (U : Set E) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, (∀ i, f i y ≠ 0) ∧
      ∀ i j, {z | f i z = 0} ≠ {z | f j z = 0} → ∀ t : ℝ,
        ¬ (f i (AffineMap.lineMap x y t) = 0 ∧ f j (AffineMap.lineMap x y t) = 0) := by
  classical
  let J := {p : ι × ι // {z | f p.1 z = 0} ≠ {z | f p.2 z = 0}}
  let F : ι ⊕ J → E →ᵃ[ℝ] ℝ := Sum.elim f (fun p => crossDifference (f p.val.1) (f p.val.2) x)
  have hF : ∀ i, F i ≠ 0 := by
    intro i
    cases i with
    | inl i =>
      intro hi
      exact hx i (congrArg (fun a : E →ᵃ[ℝ] ℝ => a x) hi)
    | inr p => exact crossDifference_ne_zero _ _ x (hx _) (hx _) p.property
  have hFc : ∀ i, Continuous (F i) := by
    intro i
    cases i with
    | inl i => exact hc i
    | inr p => exact ((hc p.val.2).const_mul _).sub ((hc p.val.1).const_mul _)
  obtain ⟨y, hy, hyF⟩ := exists_avoid_finset Finset.univ F
    (fun i _ => hF i) (fun i _ => hFc i) U hU hne
  refine ⟨y, hy, (fun i => hyF (Sum.inl i) (Finset.mem_univ _)), ?_⟩
  intro i j hij t
  exact not_simultaneous_crossing (f i) (f j) x y (hx i)
    (hyF (Sum.inr ⟨(i,j),hij⟩) (Finset.mem_univ _)) t

end BGG.Weight.AffineHyperplane
