import BGG.Enveloping.PBW.Relations
import Mathlib.Tactic.Abel

/-!
# From a compatible normal form to the PBW equivalence

This file isolates the linear-algebra construction from the confluence proof.
The contextual relation is an explicit parameter in this intermediate construction.
-/

noncomputable section
namespace BGG.PBW
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}

/-- Apply a fixed word context to each ordered basis word and normalize. -/
def normalFormContext (b : Basis (Fin n) R L) (p q : List (Fin n)) :
    (OrderedWord n →₀ R) →ₗ[R] (OrderedWord n →₀ R) :=
  Finsupp.linearCombination R (fun w => normalForm b (p ++ w.val ++ q))

@[simp] theorem normalFormContext_single (b : Basis (Fin n) R L)
    (p q : List (Fin n)) (w : OrderedWord n) (r : R) :
    normalFormContext b p q (Finsupp.single w r) =
      r • normalForm b (p ++ w.val ++ q) := by
  simp [normalFormContext]

variable (b : Basis (Fin n) R L)
variable (hctx : ∀ (p q : List (Fin n)) (i j : Fin n),
  normalForm b (p ++ i :: j :: q) = normalForm b (p ++ j :: i :: q) +
    ∑ k : Fin n, b.repr ⁅b i, b j⁆ k • normalForm b (p ++ k :: q))

include hctx in
/-- Normalizing the interior before adding context gives the same result. -/
theorem normalFormContext_normalForm (p q w : List (Fin n)) :
    normalFormContext b p q (normalForm b w) = normalForm b (p ++ w ++ q) := by
  classical
  induction w using (wordOrder_wf n).induction with
  | h w ih =>
    by_cases hs : w.SortedLE
    · rw [normalForm_sorted b w hs, normalFormContext_single, one_smul]
    · rw [normalForm_eq b w]
      simp only [normalFormStep, dite_eq_right hs]
      let r := Classical.choice (exists_redex w hs)
      change normalFormContext b p q
        (normalForm b (r.pre ++ r.low :: r.high :: r.post) +
          ∑ i : Fin n, b.repr ⁅b r.high, b r.low⁆ i •
            normalForm b (r.pre ++ i :: r.post)) = _
      simp only [map_add, map_sum, map_smul, ih _ r.swap_lt, ih _ (r.correction_lt _)]
      conv_rhs => rw [r.eq_word]
      simpa only [List.append_assoc, List.cons_append] using
        (hctx (p ++ r.pre) (r.post ++ q) r.high r.low).symm

/-- Left multiplication by a basis letter on the space of normal forms. -/
def normalFormLeft (i : Fin n) : Module.End R (OrderedWord n →₀ R) :=
  normalFormContext b [i] []

@[simp] theorem normalFormLeft_single (i : Fin n) (w : OrderedWord n) (r : R) :
    normalFormLeft b i (Finsupp.single w r) = r • normalForm b (i :: w.val) := by
  simp [normalFormLeft]

include hctx in
theorem normalFormLeft_normalForm (i : Fin n) (w : List (Fin n)) :
    normalFormLeft b i (normalForm b w) = normalForm b (i :: w) := by
  simpa [normalFormLeft] using normalFormContext_normalForm b hctx [i] [] w

include hctx in
/-- The relation on two operators is checked on every ordered basis word. -/
theorem normalFormLeft_relation (i j : Fin n) :
    normalFormLeft b i * normalFormLeft b j - normalFormLeft b j * normalFormLeft b i =
      ∑ k : Fin n, b.repr ⁅b i, b j⁆ k • normalFormLeft b k := by
  apply Finsupp.basisSingleOne.ext
  intro w
  simp only [Finsupp.coe_basisSingleOne, LinearMap.sub_apply, Module.End.mul_apply,
    normalFormLeft_single, one_smul, normalFormLeft_normalForm b hctx,
    LinearMap.sum_apply, LinearMap.smul_apply]
  exact sub_eq_iff_eq_add.mpr (by
    simpa only [List.nil_append, add_comm] using hctx [] w.val i j)

/-- Extend the basis-letter operators linearly to all Lie elements. -/
def normalFormActionLinear : L →ₗ[R] Module.End R (OrderedWord n →₀ R) :=
  b.constr R (normalFormLeft b)

@[simp] theorem normalFormActionLinear_basis (i : Fin n) :
    normalFormActionLinear b (b i) = normalFormLeft b i := by
  simp [normalFormActionLinear]

include hctx in
theorem normalFormActionLinear_lie_basis (i j : Fin n) :
    normalFormActionLinear b ⁅b i, b j⁆ =
      ⁅normalFormActionLinear b (b i), normalFormActionLinear b (b j)⁆ := by
  rw [normalFormActionLinear_basis, normalFormActionLinear_basis]
  change _ = normalFormLeft b i * normalFormLeft b j - normalFormLeft b j * normalFormLeft b i
  rw [normalFormLeft_relation b hctx]
  have he := congrArg (normalFormActionLinear b) (b.sum_repr ⁅b i, b j⁆)
  simpa only [map_sum, map_smul, normalFormActionLinear_basis] using he.symm

include hctx in
theorem normalFormActionLinear_lie (x y : L) :
    normalFormActionLinear b ⁅x,y⁆ =
      ⁅normalFormActionLinear b x, normalFormActionLinear b y⁆ := by
  change normalFormActionLinear b ⁅x, y⁆ =
    normalFormActionLinear b x * normalFormActionLinear b y -
      normalFormActionLinear b y * normalFormActionLinear b x
  have hx : x ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; trivial
  have hy : y ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact normalFormActionLinear_lie_basis b hctx i j
    | zero => ext v; simp
    | add y z _ _ hy hz =>
      simp only [lie_add, map_add, hy, hz, mul_add, add_mul]
      abel
    | smul r y _ hy =>
      simp only [lie_smul, map_smul, hy, mul_smul_comm, smul_mul_assoc]
      ext v
      simp [mul_sub]
  | zero => ext v; simp
  | add x z _ _ hx hz =>
    simp only [add_lie, map_add, hx, hz, mul_add, add_mul]
    abel
  | smul r x _ hx =>
    simp only [smul_lie, map_smul, hx, mul_smul_comm, smul_mul_assoc]
    ext v
    simp [mul_sub]
/-- The normal-form operators define an actual representation of the Lie algebra. -/
def normalFormAction : L →ₗ⁅R⁆ Module.End R (OrderedWord n →₀ R) :=
  { normalFormActionLinear b with
    map_lie' := fun {x y} => normalFormActionLinear_lie b hctx x y }

end BGG.PBW








