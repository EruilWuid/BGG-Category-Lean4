import BGG.CategoryO.Projective
import BGG.CategoryO.CentralBlock

/-! Verma lifting and native projectivity in quotient-closed subcategories of O. -/
noncomputable section
namespace BGG
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular LieModule
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Every weight lying below the highest weight is enough for arbitrary Verma lifting. -/
theorem IsInCategoryO.verma_lift_of_weights_le
    {E X : Type*} [AddCommGroup E] [Module K E]
    [Module (UniversalEnvelopingAlgebra K L) E]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]
    [AddCommGroup X] [Module K X]
    [Module (UniversalEnvelopingAlgebra K L) X]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) X]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K X]
    (hE : IsInCategoryO K L H (nPos H Δ) E) (μ : H →ₗ[K] K)
    (q : E →ₗ[UniversalEnvelopingAlgebra K L] X) (hq : Function.Surjective q)
    (f : Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] X)
    (hbound : ∀ (ν : H →ₗ[K] K) (v : E), v ≠ 0 →
      (∀ h : H, UniversalEnvelopingAlgebra.ι K (h:L) • v = ν h • v) →
      WeightLE (k:=K) (fun j : Δ.support => (rootSystem H).root j) ν μ) :
    ∃ s : Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] E, q.comp s = f := by
  apply hE.verma_lift_of_no_higher_weights H Δ μ q hq f
  intro i v hv
  by_contra hn
  have hle := hbound _ v hn hv
  rw [generatorBasis_baseSupp] at hle
  have he := weightLE_antisymm Δ.linearIndepOn_root
    (weightLE_add_simpleRoot (k:=K) (fun j : Δ.support => (rootSystem H).root j) μ i) hle
  have hz : (rootSystem H).root i = 0 :=
    add_left_cancel (he.symm.trans (add_zero μ).symm)
  have hLI : LinearIndependent K (fun j : Δ.support => (rootSystem H).root j) := Δ.linearIndepOn_root
  exact hLI.ne_zero i hz

/-- A Verma module is a native categorical projective whenever a quotient-closed
subcategory of O excludes its immediate higher weights. No projectivity is assumed. -/
theorem verma_projective_of_no_higher_weights
    (P : ObjectProperty (ModuleCat.{max u v} (UniversalEnvelopingAlgebra K L)))
    (hO : ∀ M, P M → categoryOProperty K L H (nPos H Δ) M)
    (hquot : ∀ M, P M → ∀ S : Submodule (UniversalEnvelopingAlgebra K L) M,
      P (ModuleCat.of (UniversalEnvelopingAlgebra K L) (M ⧸ S)))
    (μ : H →ₗ[K] K)
    (hμ : P (ModuleCat.of (UniversalEnvelopingAlgebra K L) (Verma.Space H Δ μ)))
    (habove : ∀ M, P M → ∀ (i : Δ.support) (v : M),
      (∀ h : H, UniversalEnvelopingAlgebra.ι K (h:L) • v =
        (μ + (generatorBasis H Δ).baseSupp i) h • v) → v = 0) :
    Projective (⟨ModuleCat.of (UniversalEnvelopingAlgebra K L) (Verma.Space H Δ μ), hμ⟩ :
      P.FullSubcategory) := by
  constructor
  intro E X f q hq
  have hE : IsInCategoryO K L H (nPos H Δ) E.obj := hO E.obj E.property
  obtain ⟨s, hs⟩ := hE.verma_lift_of_no_higher_weights H Δ μ q.hom.hom
    (moduleProperty_surjective_of_epi P hquot q) f.hom.hom (habove E.obj E.property)
  refine ⟨ObjectProperty.homMk (ModuleCat.ofHom s), ?_⟩
  apply ObjectProperty.hom_ext
  exact ModuleCat.hom_ext hs

namespace CategoryO
/-- Generalized central character descends through every actual module quotient. -/
theorem hasGeneralizedCentralCharacter_quotient
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (M : ModuleCat.{max u v} (UniversalEnvelopingAlgebra K L))
    (hM : HasGeneralizedCentralCharacter χ M)
    (S : Submodule (UniversalEnvelopingAlgebra K L) M) :
    HasGeneralizedCentralCharacter χ (M ⧸ S) := by
  intro z m
  obtain ⟨v,rfl⟩ := S.mkQ_surjective m
  obtain ⟨n,hn⟩ := hM z v
  exact ⟨n, by rw [← map_smul, hn, map_zero]⟩

/-- The actual central block predicate is closed under module quotients. -/
theorem centralBlockProperty_quotient
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (M : ModuleCat.{max u v} (UniversalEnvelopingAlgebra K L))
    (hM : centralBlockProperty H Δ χ M)
    (S : Submodule (UniversalEnvelopingAlgebra K L) M) :
    centralBlockProperty H Δ χ (ModuleCat.of (UniversalEnvelopingAlgebra K L) (M ⧸ S)) := by
  exact ⟨categoryOProperty_of_surjective K L H (nPos H Δ) (ModuleCat.ofHom S.mkQ)
    S.mkQ_surjective hM.1, hasGeneralizedCentralCharacter_quotient χ M hM.2 S⟩
end CategoryO
end BGG


