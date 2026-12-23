import BGG.CategoryO.ProjectiveVerma
import BGG.CategoryO.Simple

/-! The highest-weight truncation in §3.8. -/
noncomputable section
namespace BGG.CategoryO
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

/-- The full subcategory of objects whose weights are all at most lam. -/
def boundedProperty (lam : Wt) : ObjectProperty (ModuleCat.{u} U) := fun M =>
  categoryOProperty K L H (nPos H Δ) M ∧
  ∀ (ν : Wt) (v : M), v ≠ 0 →
    (∀ h : H, UniversalEnvelopingAlgebra.ι K (h : L) • v = ν h • v) →
    WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) ν lam

theorem boundedProperty_quotient (lam : Wt) (M : ModuleCat.{u} U)
    (hM : boundedProperty H Δ lam M) (S : Submodule U M) :
    boundedProperty H Δ lam (ModuleCat.of U (M ⧸ S)) := by
  refine ⟨categoryOProperty_of_surjective K L H (nPos H Δ) (ModuleCat.ofHom S.mkQ)
    S.mkQ_surjective hM.1, ?_⟩
  intro ν v hv hw
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := M ⧸ S)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := M ⧸ S)
  have hO : IsInCategoryO K L H (nPos H Δ) M := hM.1
  have hw' : v ∈ LieModule.weightSpace (M ⧸ S) ν := (LieModule.mem_weightSpace ν v).mpr hw
  obtain ⟨w,hw,hq⟩ := exists_weight_preimage hO.2.1
    ((envelopingLinearMapToLie S.mkQ).restrictLie H) S.mkQ_surjective ν hw'
  exact hM.2 ν w (fun hz => hv (by rw [← hq,hz,map_zero])) ((LieModule.mem_weightSpace ν w).mp hw)

def boundedVerma (lam : Wt) : (boundedProperty H Δ lam).FullSubcategory := by
  refine ⟨ModuleCat.of U (Verma.Space H Δ lam), (verma_centralBlockProperty H Δ lam).1, ?_⟩
  intro ν v hv hw
  apply Verma.weight_le_highest_of_surjective H Δ lam
    (LinearMap.id (R := U) (M := Verma.Space H Δ lam)) Function.surjective_id (v := v) _ hv
  intro h
  exact (hw h).trans (IsScalarTower.algebraMap_smul U (ν h) v)

/-- No condition of dominance is needed in the truncated category. -/
theorem boundedVerma_projective (lam : Wt) : Projective (boundedVerma H Δ lam) := by
  constructor
  intro X Y f q hq
  have hX : IsInCategoryO K L H (nPos H Δ) X.obj := X.property.1
  obtain ⟨s,hs⟩ := hX.verma_lift_of_weights_le H Δ lam q.hom.hom
    (moduleProperty_surjective_of_epi _ (boundedProperty_quotient H Δ lam) q)
    f.hom.hom X.property.2
  refine ⟨ObjectProperty.homMk (ModuleCat.ofHom s), ?_⟩
  apply ObjectProperty.hom_ext
  exact ModuleCat.hom_ext hs

end BGG.CategoryO
