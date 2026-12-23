import BGG.Verma.ReflectionTransfer
import BGG.Verma.ShapovalovElementPolynomial

/-! The actual Verma-module diamond in negative enveloping coordinates.
This establishes the exact right-divisibility identity used in the Shapovalov
induction; no uniqueness-up-to-scalars premise is needed. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "U" => UniversalEnvelopingAlgebra K L

/-- Lowering a Verma generator has exactly the expected negative PBW coordinate. -/
theorem pbwEquiv_lowerVector (lam : H →ₗ[K] K) (i : Δ.support) (n : ℕ) :
    pbwEquiv H Δ lam (Center.lowerVector H Δ lam i n) =
      UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i) ^ n := by
  apply (pbwEquiv H Δ lam).symm.injective
  rw [LinearEquiv.symm_apply_apply, pbwEquiv_symm_apply, map_pow,
    PBW.envelopingMap_iota, Center.lowerVector_eq_pow_smul]
  rfl

/-- The reflected Verma map is right multiplication by a pure simple-root power. -/
theorem pbwEquiv_reflectionVermaHom (lam : H →ₗ[K] K) (i : Δ.support)
    (n : ℕ) (hlam : lam ((generatorBasis H Δ).h' i) = (n : K))
    (v : Space H Δ (lam - ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i)) :
    pbwEquiv H Δ lam (Center.reflectionVermaHom H Δ lam i n hlam v) =
      pbwEquiv H Δ _ v * UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i) ^ (n+1) := by
  rw [pbwEquiv_hom, Center.reflectionVermaHom_generator, pbwEquiv_lowerVector]

/-- The reflection diamond gives an exact enveloping identity, not merely a scalar class. -/
theorem exists_shapovalov_reflection_identity (lam μ : H →ₗ[K] K) (i : Δ.support)
    (n m : ℕ) (hlam : lam ((generatorBasis H Δ).h' i) = (n : K))
    (hμ : μ ((generatorBasis H Δ).h' i) = (m : K))
    (f : Space H Δ μ →ₗ[U] Space H Δ lam) (hf : f ≠ 0) :
    ∃ g : Space H Δ (μ - ((m+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i) →ₗ[U]
      Space H Δ (lam - ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i),
      g ≠ 0 ∧
      pbwEquiv H Δ _ (g (generator H Δ _)) *
          UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i) ^ (n+1) =
        UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i) ^ (m+1) *
          pbwEquiv H Δ lam (f (generator H Δ μ)) := by
  obtain ⟨g,hg,he⟩ := exists_reflection_transfer H Δ lam μ i n m hlam hμ f hf
  refine ⟨g,hg,?_⟩
  have hv := congrArg (pbwEquiv H Δ lam)
    (LinearMap.congr_fun he (generator H Δ _))
  simp only [LinearMap.comp_apply] at hv
  rw [pbwEquiv_reflectionVermaHom, Center.reflectionVermaHom_generator,
    pbwEquiv_hom H Δ f, pbwEquiv_lowerVector] at hv
  exact hv

/-- The actual simple-root generator of the negative enveloping algebra is nonzero. -/
theorem negativeSimple_iota_ne_zero (i : Δ.support) :
    (UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i) : UN) ≠ 0 := by
  intro hz
  have hi := PBW.iota_injective_of_basis (Module.finBasis K (nNeg H Δ))
  have he : Center.negativeSimple H Δ i = 0 := hi (hz.trans (map_zero _).symm)
  exact ((generatorBasis H Δ).sl2 i).f_ne_zero (congrArg Subtype.val he)

/-- A fixed cutoff and the actual reflection diamond give the polynomial coordinate formula.
The bound `k ≤ n+1` is an explicit input; it is the half-space restriction used
in the density stage of the Shapovalov induction. -/
theorem reflection_identity_coordinate_polynomial (lam μ : H →ₗ[K] K) (i : Δ.support)
    (n d k : ℕ) (hlam : lam ((generatorBasis H Δ).h' i) = (n : K))
    (hμ : μ ((generatorBasis H Δ).h' i) = ((n+d : ℕ) : K))
    (f : Space H Δ μ →ₗ[U] Space H Δ lam) (hf : f ≠ 0)
    (hk : (LieAlgebra.ad K UN
      (UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i)) ^ k)
        (pbwEquiv H Δ lam (f (generator H Δ μ))) = 0)
    (hdk : d ≤ k) (hkn : k ≤ n+1) :
    ∃ g : Space H Δ (μ - ((n+d+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i) →ₗ[U]
        Space H Δ (lam - ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i),
      g ≠ 0 ∧ ∀ ell : UN →ₗ[K] K,
        (quotientCoefficientPolynomial
          (UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i))
          (pbwEquiv H Δ lam (f (generator H Δ μ))) ell k d).eval ((n+1 : ℕ) : K) =
        ell (pbwEquiv H Δ _ (g (generator H Δ _))) := by
  let : NoZeroDivisors UN := BGG.enveloping_noZeroDivisors
  obtain ⟨g,hg,he⟩ := exists_shapovalov_reflection_identity H Δ lam μ i n (n+d) hlam hμ f hf
  refine ⟨g,hg,?_⟩
  intro ell
  apply quotientCoefficientPolynomial_eval (K := K) _ (negativeSimple_iota_ne_zero H Δ i)
    _ _ ell k d (n+1) hk hdk hkn
  simpa only [Nat.add_right_comm] using he

end BGG.Verma
