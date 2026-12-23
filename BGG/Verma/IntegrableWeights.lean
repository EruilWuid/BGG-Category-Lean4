import BGG.Verma.DominantFinite
import BGG.Weight.Reflection
import BGG.Weight.FiniteSupport
import BGG.Center.ChevalleyWeights
import BGG.CategoryO.FiniteWeights

/-! Weyl stability and finite dimension of dominant-integral irreducible quotients. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling LieModule
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

private theorem root_lie_weight {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] {α χ : H →ₗ[K] K} {x : L}
    (hx : ∀ h : H, ⁅(h : L),x⁆ = α h • x) {v : M}
    (hv : v ∈ weightSpace M χ) : ⁅x,v⁆ ∈ weightSpace M (χ+α) := by
  apply (mem_weightSpace _ _).mpr
  intro h
  change ⁅(h : L), ⁅x,v⁆⁆ = (χ+α) h • ⁅x,v⁆
  rw [leibniz_lie, hx, smul_lie]
  have hvh := (mem_weightSpace χ v).mp hv h
  change ⁅(h : L),v⁆ = χ h • v at hvh
  rw [hvh, lie_smul, LinearMap.add_apply, add_smul, add_comm]

/-- A simple ordinary Weyl reflection preserves the nonzero weights of a
 dominant-integral irreducible highest-weight module. -/
theorem simpleQuotient_reflected_weight (hμ : DominantIntegral H Δ μ)
    (i : Δ.support) {χ : H →ₗ[K] K} {v : SimpleQuotient H Δ μ} :
    letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := SimpleQuotient H Δ μ)
    letI := lieModuleOfEnveloping (k := K) (g := L) (M := SimpleQuotient H Δ μ)
    v ∈ weightSpace (SimpleQuotient H Δ μ) χ → v ≠ 0 →
    ∃ w : SimpleQuotient H Δ μ, w ≠ 0 ∧ w ∈ weightSpace (SimpleQuotient H Δ μ)
      ((RootPairing.Equiv.reflection (rootSystem H) i) • χ) := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := SimpleQuotient H Δ μ)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := SimpleQuotient H Δ μ)
  intro hv hv0
  let b := generatorBasis H Δ
  let ev : (H →ₗ[K] K) →ₗ[K] K := LinearMap.applyₗ (b.h' i)
  have hα : ev (b.baseSupp i) = 2 := by simp [ev, b]
  have hh : ∀ (χ : H →ₗ[K] K) (v : SimpleQuotient H Δ μ), v ∈ weightSpace (SimpleQuotient H Δ μ) χ →
      ⁅b.h i,v⁆ = ev χ • v := by
    intro χ v hv
    exact (mem_weightSpace χ v).mp hv (b.h' i)
  have he : ∀ (χ : H →ₗ[K] K) (v : SimpleQuotient H Δ μ), v ∈ weightSpace (SimpleQuotient H Δ μ) χ →
      ⁅b.e i,v⁆ ∈ weightSpace (SimpleQuotient H Δ μ) (χ+b.baseSupp i) := by
    intro χ v hv
    exact root_lie_weight H (fun h => (b.baseSupp_apply_smul_e i h).symm) hv
  have hf : ∀ (χ : H →ₗ[K] K) (v : SimpleQuotient H Δ μ), v ∈ weightSpace (SimpleQuotient H Δ μ) χ →
      ⁅b.f i,v⁆ ∈ weightSpace (SimpleQuotient H Δ μ) (χ-b.baseSupp i) := by
    intro χ v hv
    rw [sub_eq_add_neg]
    apply root_lie_weight H (α := -b.baseSupp i) ?_ hv
    intro h
    change ⁅h, b.f i⁆ = (-b.baseSupp i) h • b.f i
    simpa only [LinearMap.neg_apply, neg_smul, neg_neg] using
      congrArg Neg.neg (b.baseSupp_apply_smul_f i h).symm
  have hen : ∀v : SimpleQuotient H Δ μ, ∃n:ℕ, (toEnd K L _ (b.e i)^n) v=0 := by
    intro v
    simpa only [toEnd_pow_of_enveloping] using simpleQuotient_raising_locallyNilpotent H Δ μ i v
  have hfn : ∀v : SimpleQuotient H Δ μ, ∃n:ℕ, (toEnd K L _ (b.f i)^n) v=0 := by
    intro v
    simpa only [toEnd_pow_of_enveloping] using simpleQuotient_lowering_locallyNilpotent H Δ μ hμ i v
  obtain ⟨w,hw0,hw⟩ := WeightReflection.reflected_weight
    (fun χ : H →ₗ[K] K => (weightSpace (SimpleQuotient H Δ μ) χ).toSubmodule)
    (b.baseSupp i) ev hα (b.sl2 i) hh he hf hen hfn hv hv0
  refine ⟨w,hw0,?_⟩
  have hc : (rootSystem H).coroot i = b.h' i :=
    (Subtype.ext (generatorBasis_h H Δ i)).symm
  change w ∈ weightSpace (SimpleQuotient H Δ μ) (χ - χ (b.h' i) • b.baseSupp i) at hw
  simpa only [RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply,
    RootPairing.coroot', LinearMap.flip_apply, rootSystem_toLinearMap_apply, hc,
    b, generatorBasis_baseSupp] using hw

/-- The ordinary weight support of a dominant-integral simple quotient is Weyl stable. -/
theorem simpleQuotient_weyl_weight (hμ : DominantIntegral H Δ μ)
    (g : Center.simpleReflectionGroup H Δ) (χ : H →ₗ[K] K) :
    letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := SimpleQuotient H Δ μ)
    letI := lieModuleOfEnveloping (k := K) (g := L) (M := SimpleQuotient H Δ μ)
    (∃v : SimpleQuotient H Δ μ, v ≠ 0 ∧ v ∈ weightSpace (SimpleQuotient H Δ μ) (g • χ)) ↔
    (∃v : SimpleQuotient H Δ μ, v ≠ 0 ∧ v ∈ weightSpace (SimpleQuotient H Δ μ) χ) := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := SimpleQuotient H Δ μ)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := SimpleQuotient H Δ μ)
  rcases g with ⟨g,hg⟩
  change (∃v : SimpleQuotient H Δ μ, v ≠ 0 ∧ v ∈ weightSpace _ (g • χ)) ↔ _
  induction hg using Subgroup.closure_induction generalizing χ with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    constructor
    · rintro ⟨v,hv0,hv⟩
      obtain ⟨w,hw0,hw⟩ := simpleQuotient_reflected_weight H Δ μ hμ i hv hv0
      refine ⟨w,hw0,?_⟩
      rw [← RootPairing.Equiv.reflection_inv (rootSystem H) i, inv_smul_smul] at hw
      exact hw
    · rintro ⟨v,hv0,hv⟩
      exact simpleQuotient_reflected_weight H Δ μ hμ i hv hv0
  | one => simp only [one_smul]
  | mul x y hx hy ihx ihy =>
    rw [mul_smul, ihx, ihy]
  | inv x hx ih =>
    have he := ih (x⁻¹ • χ)
    rw [smul_inv_smul] at he
    exact he.symm

/-- Dominant-integral irreducible highest-weight modules have finitely many weights. -/
theorem simpleQuotient_weightSupport_finite (hμ : DominantIntegral H Δ μ) :
    letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := SimpleQuotient H Δ μ)
    letI := lieModuleOfEnveloping (k := K) (g := L) (M := SimpleQuotient H Δ μ)
    {χ : H →ₗ[K] K | weightSpace (SimpleQuotient H Δ μ) χ ≠ ⊥}.Finite := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := SimpleQuotient H Δ μ)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := SimpleQuotient H Δ μ)
  apply (Center.finite_weyl_bounded_weights H Δ μ).subset
  intro χ hχ g
  have hχ' : (weightSpace (SimpleQuotient H Δ μ) χ).toSubmodule ≠ ⊥ := by
    intro hz
    apply hχ
    exact LieSubmodule.toSubmodule_injective hz
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ'
  obtain ⟨w,hw0,hw⟩ := (simpleQuotient_weyl_weight H Δ μ hμ g χ).mpr ⟨v,hv0,hv⟩
  exact weight_le_highest_of_surjective H Δ μ (maximalSubmodule H Δ μ).mkQ
    (maximalSubmodule H Δ μ).mkQ_surjective ((mem_weightSpace _ _).mp hw) hw0

/-- The irreducible highest-weight quotient of every dominant-integral weight is
finite dimensional, over any characteristic-zero splitting field. -/
theorem simpleQuotient_finite_of_dominantIntegral (hμ : DominantIntegral H Δ μ) :
    Module.Finite K (SimpleQuotient H Δ μ) := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := SimpleQuotient H Δ μ)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := SimpleQuotient H Δ μ)
  have hO := simpleQuotient_isInCategoryO H Δ μ
  exact hO.2.1.finite_of_finite_support (simpleQuotient_weightSupport_finite H Δ μ hμ)
    (hO.weightSpace_finite H Δ)

/-- Finite-dimensional irreducible highest-weight modules are exactly those with
 dominant-integral highest weight. -/
theorem simpleQuotient_finite_iff_dominantIntegral :
    Module.Finite K (SimpleQuotient H Δ μ) ↔ DominantIntegral H Δ μ := by
  constructor
  · intro h
    let := h
    exact dominantIntegral_of_simpleQuotient_finite H Δ μ
  · exact simpleQuotient_finite_of_dominantIntegral H Δ μ

end BGG.Verma




