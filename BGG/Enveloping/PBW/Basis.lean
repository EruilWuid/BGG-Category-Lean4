import BGG.Enveloping.PBW.Context
import BGG.Enveloping.PBW.BasisConstruction

/-!
# PBW for a finite free Lie algebra

For a basis indexed by Fin n over any commutative ring, the nondecreasing words
are a basis of the universal enveloping algebra. All contextual normal-form
relations used here are proved in Context.lean.
-/

noncomputable section
namespace BGG.PBW
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}
variable (b : Basis (Fin n) R L)

/-- The enveloping algebra acts on ordered-word normal forms. -/
def normalFormRepresentation :
    UniversalEnvelopingAlgebra R L →ₐ[R] Module.End R (OrderedWord n →₀ R) :=
  UniversalEnvelopingAlgebra.lift R
    (normalFormAction b (normalForm_context_relation b))

/-- Apply an enveloping-algebra element to the empty normal form. -/
def normalFormFromEnveloping :
    UniversalEnvelopingAlgebra R L →ₗ[R] (OrderedWord n →₀ R) where
  toFun a := normalFormRepresentation b a (normalForm b [])
  map_add' a c := by simp
  map_smul' r a := by simp

/-- The representation recovers the recursively constructed normal form of every word. -/
theorem normalFormFromEnveloping_word (w : List (Fin n)) :
    normalFormFromEnveloping b (word b w) = normalForm b w := by
  change normalFormRepresentation b (word b w) (normalForm b []) = normalForm b w
  induction w with
  | nil => rw [word_nil, map_one]; rfl
  | cons i w ih =>
    rw [word_cons, map_mul, Module.End.mul_apply, ih]
    change UniversalEnvelopingAlgebra.lift R
      (normalFormAction b (normalForm_context_relation b))
      (UniversalEnvelopingAlgebra.ι R (b i)) (normalForm b w) = _
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    change normalFormActionLinear b (b i) (normalForm b w) = _
    rw [normalFormActionLinear_basis]
    exact normalFormLeft_normalForm b (normalForm_context_relation b) i w

/-- Normalization is a left inverse to the evaluation of ordered linear combinations. -/
theorem normalFormFromEnveloping_leftInverse :
    Function.LeftInverse (normalFormFromEnveloping b) (normalFormEval b) := by
  have he : (normalFormFromEnveloping b).comp (normalFormEval b) = LinearMap.id := by
    apply Finsupp.basisSingleOne.ext
    intro w
    simp only [Finsupp.coe_basisSingleOne, LinearMap.comp_apply,
      normalFormEval_single, one_smul, normalFormFromEnveloping_word,
      normalForm_sorted b w.val w.property, LinearMap.id_apply]
  exact fun v => LinearMap.congr_fun he v

/-- PBW linear independence, expressed as injectivity of ordered-word evaluation. -/
theorem normalFormEval_injective : Function.Injective (normalFormEval b) :=
  (normalFormFromEnveloping_leftInverse b).injective

/-- Ordered-word evaluation is surjective, using the independently proved spanning result. -/
theorem normalFormEval_surjective : Function.Surjective (normalFormEval b) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← span_word b]
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  exact ⟨normalForm b w, normalForm_sound b w⟩

/-- The PBW coordinate equivalence. Its forward map evaluates ordered words in U(L). -/
def pbwEquiv : (OrderedWord n →₀ R) ≃ₗ[R] UniversalEnvelopingAlgebra R L :=
  LinearEquiv.ofBijective (normalFormEval b)
    ⟨normalFormEval_injective b, normalFormEval_surjective b⟩

@[simp] theorem pbwEquiv_apply (v : OrderedWord n →₀ R) :
    pbwEquiv b v = normalFormEval b v := rfl

/-- The nondecreasing basis monomials form a basis of the enveloping algebra. -/
def orderedMonomialBasis : Basis (OrderedWord n) R (UniversalEnvelopingAlgebra R L) :=
  Finsupp.basisSingleOne.map (pbwEquiv b)

@[simp] theorem orderedMonomialBasis_apply (w : OrderedWord n) :
    orderedMonomialBasis b w = word b w.val := by
  simp [orderedMonomialBasis, Finsupp.coe_basisSingleOne]

/-- The usual statement of PBW linear independence for finite ordered bases. -/
theorem orderedMonomials_linearIndependent :
    LinearIndependent R (fun w : OrderedWord n => word b w.val) := by
  have he : (orderedMonomialBasis b : OrderedWord n → UniversalEnvelopingAlgebra R L) =
      (fun w => word b w.val) := funext (orderedMonomialBasis_apply b)
  rw [← he]
  exact (orderedMonomialBasis b).linearIndependent

/-- The normal-form representation is faithful: an element is detected on the empty word. -/
theorem normalFormFromEnveloping_injective :
    Function.Injective (normalFormFromEnveloping b) := by
  intro a c he
  obtain ⟨v, rfl⟩ := normalFormEval_surjective b a
  obtain ⟨w, rfl⟩ := normalFormEval_surjective b c
  rw [normalFormFromEnveloping_leftInverse b v,
    normalFormFromEnveloping_leftInverse b w] at he
  exact congrArg (normalFormEval b) he


/-- The images of the original Lie basis are linearly independent. -/
theorem iota_basis_linearIndependent :
    LinearIndependent R (fun i : Fin n => UniversalEnvelopingAlgebra.ι R (b i)) := by
  let singleWord : Fin n → OrderedWord n := fun i => ⟨[i], List.sortedLE_iff_pairwise.mpr (by simp)⟩
  have hinj : Function.Injective singleWord := by
    intro i j h
    have he : [i] = [j] := congrArg Subtype.val h
    exact (List.cons.inj he).1
  have h := (orderedMonomials_linearIndependent b).comp singleWord hinj
  change LinearIndependent R (fun i : Fin n => word b [i]) at h
  simpa only [word_cons, word_nil, mul_one] using h

include b in
/-- PBW embeds every finite free Lie algebra into its enveloping algebra,
without a faithful-representation or semisimplicity hypothesis. -/
theorem iota_injective_of_basis :
    Function.Injective (UniversalEnvelopingAlgebra.ι R (L := L)) := by
  have he : b.constr R (fun i => UniversalEnvelopingAlgebra.ι R (b i)) =
      (UniversalEnvelopingAlgebra.ι R (L := L)).toLinearMap := by
    apply b.ext
    intro i
    simp
  have hh := b.injective_constr_of_linearIndependent (R₂ := R)
    (iota_basis_linearIndependent b)
  rw [he] at hh
  exact hh
end BGG.PBW



