import BGG.Verma.Relations
import BGG.Enveloping.Submodules
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Highest-weight relation quotients

The Cartan and positive subalgebras are explicit input data. No triangular decomposition
or PBW theorem is assumed here. The universal property does not imply this quotient
is nonzero; that is a separate theorem for genuine root-theoretic data.
-/

noncomputable section
namespace BGG
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]

abbrev Enveloping := UniversalEnvelopingAlgebra k g

/-- Relations for vectors killed by N and of H-weight μ. -/
def highestWeightRelations (H N : LieSubalgebra k g) (μ : H →ₗ[k] k) :
    N ⊕ H → Enveloping (k := k) (g := g) × k
  | Sum.inl x => (UniversalEnvelopingAlgebra.ι k (x : g), 0)
  | Sum.inr h => (UniversalEnvelopingAlgebra.ι k (h : g), μ h)

abbrev HighestWeightQuotient (H N : LieSubalgebra k g) (μ : H →ₗ[k] k) :=
  RelationQuotient (highestWeightRelations H N μ)

namespace HighestWeightQuotient
variable (H N : LieSubalgebra k g) (μ : H →ₗ[k] k)

abbrev generator : HighestWeightQuotient H N μ :=
  RelationQuotient.generator (highestWeightRelations H N μ)

@[simp] theorem positive_generator (x : N) :
    UniversalEnvelopingAlgebra.ι k (x : g) • generator H N μ = 0 := by
  have hh := RelationQuotient.relation (highestWeightRelations H N μ) (Sum.inl x)
  simpa only [highestWeightRelations, zero_smul] using hh

@[simp] theorem cartan_generator (h : H) :
    UniversalEnvelopingAlgebra.ι k (h : g) • generator H N μ = μ h • generator H N μ :=
  RelationQuotient.relation (highestWeightRelations H N μ) (Sum.inr h)

theorem cyclic :
    Submodule.span (Enveloping (k := k) (g := g)) {generator H N μ} = ⊤ :=
  RelationQuotient.generator_cyclic (highestWeightRelations H N μ)

/-- Every highest-weight relation quotient satisfies the finite-generation condition O1. -/
instance finite : Module.Finite (Enveloping (k := k) (g := g))
    (HighestWeightQuotient H N μ) := inferInstanceAs
  (Module.Finite (Enveloping (k := k) (g := g))
    ((Enveloping (k := k) (g := g)) ⧸ relationIdeal (highestWeightRelations H N μ)))

variable {M : Type*} [AddCommGroup M] [Module k M]
  [Module (Enveloping (k := k) (g := g)) M]
  [IsScalarTower k (Enveloping (k := k) (g := g)) M]

/-- The defining equations on a proposed image of the highest-weight generator. -/
def IsHighestWeight (v : M) : Prop :=
  (∀ x : N, UniversalEnvelopingAlgebra.ι k (x : g) • v = 0) ∧
  (∀ h : H, UniversalEnvelopingAlgebra.ι k (h : g) • v = μ h • v)

lemma relations_of_highestWeight {v : M} (hv : IsHighestWeight H N μ v) :
    ∀ i, (highestWeightRelations H N μ i).1 • v =
      (highestWeightRelations H N μ i).2 • v := by
  intro i
  cases i with
  | inl x => simpa only [highestWeightRelations, zero_smul] using hv.1 x
  | inr h => exact hv.2 h

/-- Existence of the universal homomorphism. -/
def lift {v : M} (hv : IsHighestWeight H N μ v) :
    HighestWeightQuotient H N μ →ₗ[Enveloping (k := k) (g := g)] M :=
  RelationQuotient.universalMapOfScalar (highestWeightRelations H N μ)
    (relations_of_highestWeight H N μ hv)

@[simp] theorem lift_generator {v : M} (hv : IsHighestWeight H N μ v) :
    lift H N μ hv (generator H N μ) = v :=
  RelationQuotient.universalMapOfScalar_generator _ _

@[ext] theorem hom_ext {f₁ f₂ :
    HighestWeightQuotient H N μ →ₗ[Enveloping (k := k) (g := g)] M}
    (hh : f₁ (generator H N μ) = f₂ (generator H N μ)) : f₁ = f₂ :=
  RelationQuotient.hom_ext _ hh

theorem existsUnique_lift (v : M) (hv : IsHighestWeight H N μ v) :
    ∃! f : HighestWeightQuotient H N μ →ₗ[Enveloping (k := k) (g := g)] M,
      f (generator H N μ) = v :=
  ⟨lift H N μ hv, lift_generator H N μ hv,
    fun f hf => hom_ext H N μ (hf.trans (lift_generator H N μ hv).symm)⟩

/-- Evaluation at the generator identifies homomorphisms with highest-weight vectors. -/
def homEquiv :
    (HighestWeightQuotient H N μ →ₗ[Enveloping (k := k) (g := g)] M) ≃
      {v : M // IsHighestWeight H N μ v} where
  toFun f := ⟨f (generator H N μ), by
    constructor
    · intro x
      rw [← map_smul, positive_generator, map_zero]
    · intro h
      rw [← map_smul, cartan_generator]
      exact (f.restrictScalars k).map_smul (μ h) (generator H N μ)⟩
  invFun v := lift H N μ v.property
  left_inv f := hom_ext H N μ (lift_generator H N μ _)
  right_inv v := Subtype.ext (lift_generator H N μ v.property)

/-- An independent nonzero highest-weight vector witnesses nontriviality of the quotient. -/
theorem generator_ne_zero_of_model {v : M} (hv : IsHighestWeight H N μ v) (hv0 : v ≠ 0) :
    generator H N μ ≠ 0 := by
  intro hzero
  apply hv0
  rw [← lift_generator H N μ hv, hzero, map_zero]

end HighestWeightQuotient
end BGG
