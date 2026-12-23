import BGG.CategoryO.CentralVermaChain
import BGG.CategoryO.Category
import BGG.CategoryO.NaturalProjection
import BGG.Center.SimpleCharacter

/-! The generalized central-character subcategory and its natural projections. -/
noncomputable section
namespace BGG.CategoryO
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
universe u v
variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Generalized central character stated directly in the enveloping action,
so it is independent of how scalar restriction is bundled. -/
def HasGeneralizedCentralCharacter
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (M : Type*) [AddCommGroup M] [Module (UniversalEnvelopingAlgebra K L) M] : Prop :=
  ∀ (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) (m : M),
    ∃ n : ℕ, (z.val - algebraMap K (UniversalEnvelopingAlgebra K L) (χ z))^n • m = 0

/-- The actual full subcategory of O with a fixed generalized central character. -/
def centralBlockProperty
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (M : ModuleCat.{max u v} (UniversalEnvelopingAlgebra K L)) : Prop :=
  categoryOProperty K L H (nPos H Δ) M ∧ HasGeneralizedCentralCharacter χ M

variable {M : Type (max u v)} [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

/-- The bundled scalar restriction agrees with any compatible existing scalar action. -/
theorem categoryOProperty_of_isInCategoryO (hO : IsInCategoryO K L H (nPos H Δ) M) :
    categoryOProperty K L H (nPos H Δ) (ModuleCat.of (UniversalEnvelopingAlgebra K L) M) := by
  have he : Module.compHom M (algebraMap K (UniversalEnvelopingAlgebra K L)) =
      (inferInstance : Module K M) := by
    apply Module.ext'
    intro r m
    exact IsScalarTower.algebraMap_smul (UniversalEnvelopingAlgebra K L) r m
  unfold categoryOProperty
  cases he
  exact hO

/-- Scalar central action implies the generalized character condition. -/
theorem hasGeneralizedCentralCharacter_of_scalar
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (hχ : ∀ z : Subalgebra.center K (UniversalEnvelopingAlgebra K L), ∀ m : M, z.val • m = χ z • m) :
    HasGeneralizedCentralCharacter χ M := by
  intro z m
  refine ⟨1, ?_⟩
  rw [pow_one, sub_smul, IsScalarTower.algebraMap_smul, hχ, sub_self]

/-- Every Verma module belongs to its actual generalized central-character subcategory. -/
theorem verma_centralBlockProperty (μ : H →ₗ[K] K) :
    centralBlockProperty H Δ (Center.centralCharacter H Δ μ)
      (ModuleCat.of (UniversalEnvelopingAlgebra K L) (Verma.Space H Δ μ)) := by
  exact ⟨categoryOProperty_of_isInCategoryO H Δ (Verma.isInCategoryO H Δ μ),
    hasGeneralizedCentralCharacter_of_scalar (Center.centralCharacter H Δ μ) (Center.central_smul H Δ μ)⟩

/-- The simple head belongs to the same actual central-character subcategory. -/
theorem simple_centralBlockProperty (μ : H →ₗ[K] K) :
    centralBlockProperty H Δ (Center.centralCharacter H Δ μ)
      (ModuleCat.of (UniversalEnvelopingAlgebra K L) (Verma.SimpleQuotient H Δ μ)) := by
  exact ⟨categoryOProperty_of_isInCategoryO H Δ (Verma.simpleQuotient_isInCategoryO H Δ μ),
    hasGeneralizedCentralCharacter_of_scalar (Center.centralCharacter H Δ μ)
      (Center.central_smul_simpleQuotient H Δ μ)⟩

/-- Membership transported along equality of the actual central character. -/
theorem verma_mem_centralBlock
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (μ : H →ₗ[K] K) (hμ : Center.centralCharacter H Δ μ = χ) :
    centralBlockProperty H Δ χ (ModuleCat.of (UniversalEnvelopingAlgebra K L) (Verma.Space H Δ μ)) :=
  hμ ▸ verma_centralBlockProperty H Δ μ

/-- A natural projection makes the same choice along every actual Verma embedding chain. -/
theorem projection_zero_iff_of_vermaChain
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (e : NaturalModuleProjection (centralBlockProperty H Δ χ))
    {μ ν : H →ₗ[K] K} (h : VermaChain H Δ μ ν)
    (hμ : Center.centralCharacter H Δ μ = χ) (hν : Center.centralCharacter H Δ ν = χ) :
    e.value _ (verma_mem_centralBlock H Δ χ μ hμ) = 0 ↔
      e.value _ (verma_mem_centralBlock H Δ χ ν hν) = 0 := by
  induction h with
  | refl μ => rfl
  | symm h ih => exact (ih hν hμ).symm
  | @trans μ ν ξ h h' ih ih' =>
    have hm : Center.centralCharacter H Δ ν = χ := (h.centralCharacter_eq H Δ).symm.trans hμ
    exact (ih hμ hm).trans (ih' hm hν)
  | @embedding μ ν f hf =>
    apply Iff.symm
    apply e.zero_iff_of_nonzero _ _ _ _ (Verma.indecomposable H Δ ν) (Verma.indecomposable H Δ μ) f
    intro hz
    have hh := hf (show f (Verma.generator H Δ ν) = f 0 by rw [hz]; rfl)
    exact Verma.generator_ne_zero H Δ ν hh

open scoped ModuleCat.Algebra

/-- The fixed generalized central-character subcategory is closed under submodules. -/
theorem centralBlockProperty_submodule
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (M : ModuleCat.{max u v} (UniversalEnvelopingAlgebra K L))
    (hM : centralBlockProperty H Δ χ M) (S : Submodule (UniversalEnvelopingAlgebra K L) M) :
    centralBlockProperty H Δ χ (ModuleCat.of (UniversalEnvelopingAlgebra K L) S) := by
  let : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
  have hO : IsInCategoryO K L H (nPos H Δ) M := hM.1
  refine ⟨categoryOProperty_of_isInCategoryO H Δ (hO.submodule S), ?_⟩
  intro z s
  obtain ⟨n,hn⟩ := hM.2 z s.val
  exact ⟨n, Subtype.ext hn⟩

/-- A scalar character coinciding with a generalized character on a nonzero
module is necessarily that character. -/
theorem scalar_character_eq_of_generalized [Nontrivial M]
    (χ η : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (hχ : HasGeneralizedCentralCharacter χ M)
    (hη : ∀ z : Subalgebra.center K (UniversalEnvelopingAlgebra K L), ∀ m : M,
      z.val • m = η z • m) : η = χ := by
  obtain ⟨v,hv⟩ := exists_ne (0 : M)
  apply AlgHom.ext
  intro z
  let a := z.val - algebraMap K (UniversalEnvelopingAlgebra K L) (χ z)
  have ha (m : M) : a • m = (η z - χ z) • m := by
    simp only [a, sub_smul, IsScalarTower.algebraMap_smul, hη]
  have hp (n : ℕ) : a^n • v = (η z - χ z)^n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ', mul_smul, ha, ih]
  obtain ⟨n,hn⟩ := hχ z v
  change a^n • v = 0 at hn
  rw [hp] at hn
  exact sub_eq_zero.mp (pow_eq_zero_iff'.mp ((smul_eq_zero.mp hn).resolve_right hv)).1

/-- Vanishing on one integral Verma module forces vanishing on its whole
 generalized central-character subcategory. -/
theorem projection_zero_of_integral_verma (μ : H →ₗ[K] K)
    (hint : Center.IntegralWeight H Δ μ)
    (e : NaturalModuleProjection (centralBlockProperty H Δ (Center.centralCharacter H Δ μ)))
    (hzero : e.value _ (verma_centralBlockProperty H Δ μ) = 0) :
    ∀ (M : ModuleCat.{max u v} (UniversalEnvelopingAlgebra K L))
      (hM : centralBlockProperty H Δ (Center.centralCharacter H Δ μ) M), e.value M hM = 0 := by
  have hall (ν : H →ₗ[K] K) (hν : Center.centralCharacter H Δ ν = Center.centralCharacter H Δ μ) :
      e.value _ (verma_mem_centralBlock H Δ (Center.centralCharacter H Δ μ) ν hν) = 0 := by
    have hc := (centralVermaChain_of_integral H Δ μ ν hint hν).1
    exact (projection_zero_iff_of_vermaChain H Δ _ e hc rfl hν).mp hzero
  intro M hM
  let : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
  have hO : IsInCategoryO K L H (nPos H Δ) M := hM.1
  let : IsFiniteLength (UniversalEnvelopingAlgebra K L) M := hO.isFiniteLength H Δ
  let : IsArtinian (UniversalEnvelopingAlgebra K L) M :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (hO.isFiniteLength H Δ)).2
  let hsub := centralBlockProperty_submodule H Δ (Center.centralCharacter H Δ μ) M hM
  apply e.zero_of_zero_on_simples M hM hsub
  intro S hs
  let : IsSimpleModule (UniversalEnvelopingAlgebra K L) S := hs
  let : Nontrivial S := IsSimpleModule.nontrivial (UniversalEnvelopingAlgebra K L) S
  have hSO := hO.submodule S
  obtain ⟨ν, ⟨f⟩⟩ := hSO.exists_simpleQuotient_equiv H Δ
  have hν : Center.centralCharacter H Δ ν = Center.centralCharacter H Δ μ :=
    scalar_character_eq_of_generalized (M := S) _ _ (hsub S).2
      (Center.central_smul_of_simpleQuotient_equiv H Δ ν f)
  let q : Verma.Space H Δ ν →ₗ[UniversalEnvelopingAlgebra K L] S :=
    f.symm.toLinearMap.comp (Verma.maximalSubmodule H Δ ν).mkQ
  exact e.zero_on_surjective _ _ (verma_mem_centralBlock H Δ _ ν hν) (hsub S) q
    (f.symm.surjective.comp (Verma.maximalSubmodule H Δ ν).mkQ_surjective) (hall ν hν)

/-- An integral generalized central-character subcategory has no nontrivial
natural idempotent projection: every such projection is zero on all objects or
identity on all objects. This is the direct-product indecomposability criterion
for the central subcategory, proved using actual Verma chains and finite length. -/
theorem integral_centralBlock_naturalProjection_trivial (μ : H →ₗ[K] K)
    (hint : Center.IntegralWeight H Δ μ)
    (e : NaturalModuleProjection (centralBlockProperty H Δ (Center.centralCharacter H Δ μ))) :
    (∀ (M : ModuleCat.{max u v} (UniversalEnvelopingAlgebra K L))
      (hM : centralBlockProperty H Δ (Center.centralCharacter H Δ μ) M), e.value M hM = 0) ∨
    (∀ (M : ModuleCat.{max u v} (UniversalEnvelopingAlgebra K L))
      (hM : centralBlockProperty H Δ (Center.centralCharacter H Δ μ) M), e.value M hM = 1) := by
  rcases e.value_zero_or_one _ (verma_centralBlockProperty H Δ μ) (Verma.indecomposable H Δ μ) with hz | ho
  · exact Or.inl (projection_zero_of_integral_verma H Δ μ hint e hz)
  · right
    have hz : e.complement.value _ (verma_centralBlockProperty H Δ μ) = 0 := by
      change 1 - e.value _ (verma_centralBlockProperty H Δ μ) = 0
      rw [ho, sub_self]
    have hall := projection_zero_of_integral_verma H Δ μ hint e.complement hz
    intro M hM
    exact (sub_eq_zero.mp (hall M hM)).symm

/-- The raw enveloping-power definition is exactly the previously constructed
generalized central-character component being the whole module. -/
theorem hasGeneralizedCentralCharacter_iff_space_eq_top
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) :
    HasGeneralizedCentralCharacter χ M ↔ Center.centralCharacterSpace (M := M) χ = ⊤ := by
  have hp (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) (n : ℕ) (m : M) :
      ((Center.centralAction (M := M) z - algebraMap K (Module.End K M) (χ z))^n) m =
        (z.val - algebraMap K (UniversalEnvelopingAlgebra K L) (χ z))^n • m := by
    have he : (Algebra.lsmul K K M)
        (z.val - algebraMap K (UniversalEnvelopingAlgebra K L) (χ z)) =
        Center.centralAction (M := M) z - algebraMap K (Module.End K M) (χ z) := by
      rw [map_sub, AlgHom.commutes]
      rfl
    rw [← he, ← map_pow]
    rfl
  constructor
  · intro h
    apply top_unique
    intro m hm
    rw [Center.mem_centralCharacterSpace]
    intro z
    obtain ⟨n,hn⟩ := h z m
    exact ⟨n, (hp z n m).trans hn⟩
  · intro h z m
    have hm : m ∈ Center.centralCharacterSpace (M := M) χ := by rw [h]; trivial
    obtain ⟨n,hn⟩ := (Center.mem_centralCharacterSpace χ m).mp hm z
    exact ⟨n, (hp z n m).symm.trans hn⟩

end BGG.CategoryO






