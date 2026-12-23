import BGG.Center.Blocks
import Mathlib.Algebra.Exact.Basic

noncomputable section
namespace BGG.CentralProjectionExact
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Center
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
-- All maps below are linear over the full enveloping algebra.

variable {M N P : Type*} [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M] [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N] [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K N] [AddCommGroup P] [Module K P] [Module (UniversalEnvelopingAlgebra K L) P] [IsScalarTower K (UniversalEnvelopingAlgebra K L) P]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K P]
-- Each summand is taken for the actual generalized central action.

theorem preserves (f : M →ₗ[(UniversalEnvelopingAlgebra K L)] N) (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) → K) (x : M) (hx : x ∈ (generalizedCentralSpace (K := K) (L := L) χ)) : f x ∈ (generalizedCentralSpace (K := K) (L := L) χ) := by
  change x ∈ (⨅ z, (centralAction (M := M) z).maxGenEigenspace (χ z) : Submodule K M) at hx
  change f x ∈ (⨅ z, (centralAction (M := N) z).maxGenEigenspace (χ z) : Submodule K N)
  simp only [Submodule.mem_iInf] at hx ⊢
  intro z
  exact Module.End.mapsTo_genEigenspace_of_comp (f.restrictScalars K)
    (by ext m; exact (f.map_smul z.val m).symm) (χ z) ⊤ (hx z)

def restrictMap (f : M →ₗ[(UniversalEnvelopingAlgebra K L)] N) (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) → K) :
    generalizedCentralSpace (M := M) χ →ₗ[(UniversalEnvelopingAlgebra K L)] generalizedCentralSpace (M := N) χ :=
  f.restrict (preserves f χ)

variable (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
-- The direct-sum projections are available on objects of O.

def projection (hM : IsInCategoryO K L H (nPos H Δ) M) (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) → K) : M →ₗ[(UniversalEnvelopingAlgebra K L)] generalizedCentralSpace (M := M) χ := by
  classical
  exact (DirectSum.component (UniversalEnvelopingAlgebra K L) _ _ χ).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (generalizedCentralSpace_isInternal H Δ hM)).symm.toLinearMap

theorem projection_mem (hM : IsInCategoryO K L H (nPos H Δ) M) {χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) → K} {x : M} (hx : x ∈ (generalizedCentralSpace (K := K) (L := L) χ)) :
    projection H Δ hM χ x = ⟨x,hx⟩ := by
  classical
  exact (generalizedCentralSpace_isInternal H Δ hM).ofBijective_coeLinearMap_of_mem hx

theorem projection_other (hM : IsInCategoryO K L H (nPos H Δ) M) {χ ψ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) → K} (hne : ψ ≠ χ) {x : M} (hx : x ∈ (generalizedCentralSpace (K := K) (L := L) ψ)) :
    projection H Δ hM χ x = 0 := by
  classical
  exact (generalizedCentralSpace_isInternal H Δ hM).ofBijective_coeLinearMap_of_mem_ne hne hx

theorem naturality (hM : IsInCategoryO K L H (nPos H Δ) M) (hN : IsInCategoryO K L H (nPos H Δ) N) (f : M →ₗ[(UniversalEnvelopingAlgebra K L)] N) (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) → K) (x : M) :
    restrictMap f χ (projection H Δ hM χ x) = projection H Δ hN χ (f x) := by
  have htop : x ∈ ⨆ ψ, generalizedCentralSpace (M := M) (K := K) (L := L) ψ := by
    rw [generalizedCentralSpace_iSup_eq_top H Δ hM]; trivial
  refine Submodule.iSup_induction _ (motive := fun y => restrictMap f χ (projection H Δ hM χ y) = projection H Δ hN χ (f y)) htop ?_ ?_ ?_
  · intro ψ y hy
    by_cases he : ψ = χ
    · subst ψ
      rw [projection_mem H Δ hM hy, projection_mem H Δ hN (preserves f χ y hy)]
      rfl
    · rw [projection_other H Δ hM he hy, map_zero,
        projection_other H Δ hN he (preserves f ψ y hy)]
  · simp
  · intro y z hy hz
    simp only [map_add, hy, hz]

theorem restrict_surjective (hM : IsInCategoryO K L H (nPos H Δ) M) (hN : IsInCategoryO K L H (nPos H Δ) N) (f : M →ₗ[(UniversalEnvelopingAlgebra K L)] N)
    (hf : Function.Surjective f) (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) → K) : Function.Surjective (restrictMap f χ) := by
  intro y
  obtain ⟨x, hx⟩ := hf y.val
  exact ⟨projection H Δ hM χ x, (naturality H Δ hM hN f χ x).trans
    (hx ▸ projection_mem H Δ hN y.property)⟩

theorem restrict_exact (hM : IsInCategoryO K L H (nPos H Δ) M) (hN : IsInCategoryO K L H (nPos H Δ) N) (f : M →ₗ[(UniversalEnvelopingAlgebra K L)] N) (g : N →ₗ[(UniversalEnvelopingAlgebra K L)] P)
    (he : Function.Exact f g) (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) → K) : Function.Exact (restrictMap f χ) (restrictMap g χ) := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (he y.val).mp (congrArg Subtype.val hy)
    refine ⟨projection H Δ hM χ x, ?_⟩
    rw [naturality H Δ hM hN, hx, projection_mem H Δ hN y.property]
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (he.apply_apply_eq_zero x.val)

end BGG.CentralProjectionExact
