import BGG.Verma.Indecomposable
import BGG.Center.DominantOrbit

/-! Actual indecomposable-object linkage witnesses for integral Weyl dot orbits.
The passage from this relation to extension blocks is a separate finite-length theorem. -/
noncomputable section
namespace BGG
universe u v

/-- A module occurs as an actual quotient of a submodule of another module. -/
def OccursAsSubquotient (A S M : Type*) [Ring A] [AddCommGroup S] [Module A S]
    [AddCommGroup M] [Module A M] : Prop :=
  ∃ P : Submodule A M, ∃ f : P →ₗ[A] S, Function.Surjective f

namespace CategoryO
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Connectivity through actual nonzero indecomposable objects of O and their
simple subquotients. This definition does not assert the finite-length Ext equivalence. -/
inductive IndecomposableLinkage : (H →ₗ[K] K) → (H →ₗ[K] K) → Prop
  | refl (μ) : IndecomposableLinkage μ μ
  | symm {μ ν} : IndecomposableLinkage μ ν → IndecomposableLinkage ν μ
  | trans {μ ν ξ} : IndecomposableLinkage μ ν → IndecomposableLinkage ν ξ → IndecomposableLinkage μ ξ
  | witness {μ ν} {M : Type (max u v)} [AddCommGroup M] [Module K M]
      [Module (UniversalEnvelopingAlgebra K L) M]
      [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
      [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
      (hO : IsInCategoryO K L H (nPos H Δ) M)
      (hind : ModuleIndecomposable (UniversalEnvelopingAlgebra K L) M)
      (hμ : OccursAsSubquotient (UniversalEnvelopingAlgebra K L) (Verma.SimpleQuotient H Δ μ) M)
      (hν : OccursAsSubquotient (UniversalEnvelopingAlgebra K L) (Verma.SimpleQuotient H Δ ν) M) :
      IndecomposableLinkage μ ν

/-- An injective Verma map puts the two simple heads in a common actual
indecomposable O-object. -/
theorem linkage_of_verma_embedding {μ ν : H →ₗ[K] K}
    (f : Verma.Space H Δ ν →ₗ[UniversalEnvelopingAlgebra K L] Verma.Space H Δ μ)
    (hf : Function.Injective f) : IndecomposableLinkage H Δ μ ν := by
  apply IndecomposableLinkage.witness (Verma.isInCategoryO H Δ μ) (Verma.indecomposable H Δ μ)
  · refine ⟨⊤, (Verma.maximalSubmodule H Δ μ).mkQ.comp (Submodule.topEquiv.toLinearMap), ?_⟩
    exact (Verma.maximalSubmodule H Δ μ).mkQ_surjective.comp Submodule.topEquiv.surjective
  · let e := LinearEquiv.ofInjective f hf
    refine ⟨f.range, (Verma.maximalSubmodule H Δ ν).mkQ.comp e.symm.toLinearMap, ?_⟩
    exact (Verma.maximalSubmodule H Δ ν).mkQ_surjective.comp e.symm.surjective

/-- The actual integral-wall Verma embedding gives linkage across a simple dot reflection. -/
theorem linkage_simpleDot_of_nat (μ : H →ₗ[K] K) (i : Δ.support) (n : ℕ)
    (hμ : μ ((generatorBasis H Δ).h' i) = (n : K)) :
    IndecomposableLinkage H Δ μ (Center.simpleDotWeight H Δ i μ) := by
  have he : Center.simpleDotWeight H Δ i μ =
      μ - ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i := by
    simp only [Center.simpleDotWeight, hμ, Nat.cast_add, Nat.cast_one]
  rw [he]
  exact linkage_of_verma_embedding H Δ (Center.reflectionVermaHom H Δ μ i n hμ)
    (Verma.reflectionVermaHom_injective H Δ μ i n hμ)

/-- Simple dot reflections are involutions, including singular walls. -/
theorem simpleDotWeight_involutive (i : Δ.support) (μ : H →ₗ[K] K) :
    Center.simpleDotWeight H Δ i (Center.simpleDotWeight H Δ i μ) = μ := by
  let : IsAddTorsionFree L := .of_isTorsionFree K L
  ext h
  simp only [Center.simpleDotWeight, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, LieAlgebra.Basis.baseSupp_apply_h', LieAlgebra.Basis.A_diag_eq_two,
    Int.cast_ofNat]
  ring

/-- Integral simple-root values give linkage in both directions of an integral wall. -/
theorem linkage_simpleDot (μ : H →ₗ[K] K) (i : Δ.support)
    (hint : ∃ z : ℤ, μ ((generatorBasis H Δ).h' i) = (z : K)) :
    IndecomposableLinkage H Δ μ (Center.simpleDotWeight H Δ i μ) := by
  let : IsAddTorsionFree L := .of_isTorsionFree K L
  obtain ⟨z,hz⟩ := hint
  by_cases hpos : 0 ≤ z
  · apply linkage_simpleDot_of_nat H Δ μ i z.toNat
    rw [hz, ← Int.toNat_of_nonneg hpos]
    norm_cast
  by_cases he : z = -1
  · have hw : Center.simpleDotWeight H Δ i μ = μ := by
      simp [Center.simpleDotWeight, hz, he]
    rw [hw]
    exact .refl μ
  · have hnonneg : 0 ≤ -z-2 := by omega
    have hν : Center.simpleDotWeight H Δ i μ ((generatorBasis H Δ).h' i) =
        (((-z-2).toNat : ℕ) : K) := by
      have hcast : (((-z-2).toNat : ℕ) : K) = ((-z-2 : ℤ) : K) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg
      rw [Center.simpleDotWeight_apply_coroot, hz, LieAlgebra.Basis.A_diag_eq_two, Int.cast_ofNat, hcast]
      push_cast
      ring
    have h := linkage_simpleDot_of_nat H Δ (Center.simpleDotWeight H Δ i μ) i _ hν
    rw [simpleDotWeight_involutive] at h
    exact h.symm

/-- The integral lattice is preserved by the Weyl dot action. -/
theorem integralWeight_dotAction (g : Center.simpleReflectionGroup H Δ) (μ : H →ₗ[K] K)
    (hμ : Center.IntegralWeight H Δ μ) : Center.IntegralWeight H Δ (Center.dotAction H Δ g μ) := by
  have hshift : Center.IntegralWeight H Δ (μ + Center.rho H Δ) := by
    intro i
    obtain ⟨z,hz⟩ := hμ i
    refine ⟨z+1, ?_⟩
    simp only [LinearMap.add_apply, Center.rho_coroot, hz, Int.cast_add, Int.cast_one]
  have hg := (Center.integralWeight_weyl_iff H Δ g (μ + Center.rho H Δ)).mpr hshift
  intro i
  obtain ⟨z,hz⟩ := hg i
  refine ⟨z-1, ?_⟩
  change (g • (μ + Center.rho H Δ) - Center.rho H Δ) ((generatorBasis H Δ).h' i) = _
  simp only [LinearMap.sub_apply, Center.rho_coroot, hz, Int.cast_sub, Int.cast_one]

/-- Every integral Weyl dot orbit is connected through actual indecomposable O-objects. -/
theorem linkage_weyl_dotAction (g : Center.simpleReflectionGroup H Δ) (μ : H →ₗ[K] K)
    (hμ : Center.IntegralWeight H Δ μ) :
    IndecomposableLinkage H Δ μ (Center.dotAction H Δ g μ) := by
  rcases g with ⟨g,hg⟩
  change IndecomposableLinkage H Δ μ (Center.dotAction H Δ g μ)
  induction hg using Subgroup.closure_induction generalizing μ with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [Center.dotAction_simpleReflection]
    exact linkage_simpleDot H Δ μ i (hμ i)
  | one =>
    rw [Center.dotAction_one]
    exact .refl μ
  | mul x y hx hy ihx ihy =>
    rw [Center.dotAction_mul]
    exact (ihy μ hμ).trans (ihx _ (integralWeight_dotAction H Δ ⟨y,hy⟩ μ hμ))
  | inv x hx ih =>
    have hi := integralWeight_dotAction H Δ (⟨x,hx⟩ : Center.simpleReflectionGroup H Δ)⁻¹ μ hμ
    have he := ih (Center.dotAction H Δ x⁻¹ μ) hi
    rw [← Center.dotAction_mul, mul_inv_cancel, Center.dotAction_one] at he
    exact he.symm

end CategoryO
end BGG



