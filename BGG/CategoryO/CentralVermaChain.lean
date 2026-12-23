import BGG.CategoryO.BlockLinkage
import BGG.CategoryO.FiniteLengthTheorem

/-! Explicit chains of actual Verma embeddings inside a single central character. -/
noncomputable section
namespace BGG.CategoryO
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- A concrete chain whose edges are actual Verma embeddings. -/
inductive VermaChain : (H →ₗ[K] K) → (H →ₗ[K] K) → Prop
  | refl (μ) : VermaChain μ μ
  | symm {μ ν} : VermaChain μ ν → VermaChain ν μ
  | trans {μ ν ξ} : VermaChain μ ν → VermaChain ν ξ → VermaChain μ ξ
  | embedding {μ ν} (f : Verma.Space H Δ ν →ₗ[UniversalEnvelopingAlgebra K L] Verma.Space H Δ μ)
      (hf : Function.Injective f) : VermaChain μ ν

/-- Every embedding edge is witnessed by common simple subquotients of an
actual indecomposable object of O. -/
theorem VermaChain.indecomposableLinkage {μ ν : H →ₗ[K] K} (h : VermaChain H Δ μ ν) :
    IndecomposableLinkage H Δ μ ν := by
  induction h with
  | refl μ => exact .refl μ
  | symm h ih => exact ih.symm
  | trans h h' ih ih' => exact ih.trans ih'
  | embedding f hf => exact linkage_of_verma_embedding H Δ f hf

/-- A nonzero Verma embedding preserves the actual central character. -/
theorem centralCharacter_eq_of_verma_embedding {μ ν : H →ₗ[K] K}
    (f : Verma.Space H Δ ν →ₗ[UniversalEnvelopingAlgebra K L] Verma.Space H Δ μ)
    (hf : Function.Injective f) : Center.centralCharacter H Δ μ = Center.centralCharacter H Δ ν := by
  apply AlgHom.ext
  intro z
  have hv : f (Verma.generator H Δ ν) ≠ 0 := by
    intro hz
    exact Verma.generator_ne_zero H Δ ν (hf (hz.trans (map_zero f).symm))
  apply smul_left_injective K hv
  change Center.centralCharacter H Δ μ z • f (Verma.generator H Δ ν) = Center.centralCharacter H Δ ν z • f (Verma.generator H Δ ν)
  rw [← Center.central_smul H Δ μ, ← map_smul, Center.central_smul H Δ ν]
  exact (f.restrictScalars K).map_smul _ _

/-- All vertices of a Verma chain carry the same central character. -/
theorem VermaChain.centralCharacter_eq {μ ν : H →ₗ[K] K} (h : VermaChain H Δ μ ν) :
    Center.centralCharacter H Δ μ = Center.centralCharacter H Δ ν := by
  induction h with
  | refl μ => rfl
  | symm h ih => exact ih.symm
  | trans h h' ih ih' => exact ih.trans ih'
  | embedding f hf => exact centralCharacter_eq_of_verma_embedding H Δ f hf
/-- The actual integral-wall Verma embedding gives linkage across a simple dot reflection. -/
theorem vermaChain_simpleDot_of_nat (μ : H →ₗ[K] K) (i : Δ.support) (n : ℕ)
    (hμ : μ ((generatorBasis H Δ).h' i) = (n : K)) :
    VermaChain H Δ μ (Center.simpleDotWeight H Δ i μ) := by
  have he : Center.simpleDotWeight H Δ i μ =
      μ - ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i := by
    simp only [Center.simpleDotWeight, hμ, Nat.cast_add, Nat.cast_one]
  rw [he]
  exact VermaChain.embedding (Center.reflectionVermaHom H Δ μ i n hμ)
    (Verma.reflectionVermaHom_injective H Δ μ i n hμ)

/-- Simple dot reflections are involutions, including singular walls. -/
private theorem chain_simpleDotWeight_involutive (i : Δ.support) (μ : H →ₗ[K] K) :
    Center.simpleDotWeight H Δ i (Center.simpleDotWeight H Δ i μ) = μ := by
  let : IsAddTorsionFree L := .of_isTorsionFree K L
  ext h
  simp only [Center.simpleDotWeight, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, LieAlgebra.Basis.baseSupp_apply_h', LieAlgebra.Basis.A_diag_eq_two,
    Int.cast_ofNat]
  ring

/-- Integral simple-root values give linkage in both directions of an integral wall. -/
theorem vermaChain_simpleDot (μ : H →ₗ[K] K) (i : Δ.support)
    (hint : ∃ z : ℤ, μ ((generatorBasis H Δ).h' i) = (z : K)) :
    VermaChain H Δ μ (Center.simpleDotWeight H Δ i μ) := by
  let : IsAddTorsionFree L := .of_isTorsionFree K L
  obtain ⟨z,hz⟩ := hint
  by_cases hpos : 0 ≤ z
  · apply vermaChain_simpleDot_of_nat H Δ μ i z.toNat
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
    have h := vermaChain_simpleDot_of_nat H Δ (Center.simpleDotWeight H Δ i μ) i _ hν
    rw [chain_simpleDotWeight_involutive] at h
    exact h.symm

/-- The integral lattice is preserved by the Weyl dot action. -/
private theorem chain_integralWeight_dotAction (g : Center.simpleReflectionGroup H Δ) (μ : H →ₗ[K] K)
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
theorem vermaChain_weyl_dotAction (g : Center.simpleReflectionGroup H Δ) (μ : H →ₗ[K] K)
    (hμ : Center.IntegralWeight H Δ μ) :
    VermaChain H Δ μ (Center.dotAction H Δ g μ) := by
  rcases g with ⟨g,hg⟩
  change VermaChain H Δ μ (Center.dotAction H Δ g μ)
  induction hg using Subgroup.closure_induction generalizing μ with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [Center.dotAction_simpleReflection]
    exact vermaChain_simpleDot H Δ μ i (hμ i)
  | one =>
    rw [Center.dotAction_one]
    exact .refl μ
  | mul x y hx hy ihx ihy =>
    rw [Center.dotAction_mul]
    exact (ihy μ hμ).trans (ihx _ (chain_integralWeight_dotAction H Δ ⟨y,hy⟩ μ hμ))
  | inv x hx ih =>
    have hi := chain_integralWeight_dotAction H Δ (⟨x,hx⟩ : Center.simpleReflectionGroup H Δ)⁻¹ μ hμ
    have he := ih (Center.dotAction H Δ x⁻¹ μ) hi
    rw [← Center.dotAction_mul, mul_inv_cancel, Center.dotAction_one] at he
    exact he.symm

/-- A concrete embedding chain wholly contained in the specified central character. -/
def CentralVermaChain (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (μ ν : H →ₗ[K] K) : Prop :=
  VermaChain H Δ μ ν ∧ Center.centralCharacter H Δ μ = χ

/-- Equal central characters connect every integral highest weight to every other
weight in its fiber by actual Verma embeddings, all within that same character. -/
theorem centralVermaChain_of_integral (μ ν : H →ₗ[K] K)
    (hμ : Center.IntegralWeight H Δ μ)
    (hχ : Center.centralCharacter H Δ ν = Center.centralCharacter H Δ μ) :
    CentralVermaChain H Δ (Center.centralCharacter H Δ μ) μ ν := by
  obtain ⟨g,hg⟩ := (Center.centralCharacter_eq_iff_weylDotOrbit H Δ ν μ).mp hχ
  let g' : Center.simpleReflectionGroup H Δ :=
    ⟨g.val, by rw [Center.simpleReflectionGroup_eq_weylGroup]; exact g.property⟩
  have he := vermaChain_weyl_dotAction H Δ g' μ hμ
  change VermaChain H Δ μ (Center.dotAction H Δ g μ) at he
  exact ⟨hg ▸ he, rfl⟩

end BGG.CategoryO

