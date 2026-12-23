import BGG.CategoryO.FiniteRepresentation
import BGG.CategoryO.FiniteLengthTheorem
import BGG.Center.DominantShift
import BGG.CategoryO.CentralBlock

/-! Finite-dimensional highest-weight modules and the Weyl complete-reducibility argument. -/
noncomputable section
namespace BGG.FiniteRepresentation
open BGG.Lie.RootTriangular LieAlgebra.IsKilling BGG.Center
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] (Δ : (rootSystem H).Base)

lemma dominantIntegral_add {μ ν : H →ₗ[K] K}
    (hμ : DominantIntegral H Δ μ) (hν : DominantIntegral H Δ ν) :
    DominantIntegral H Δ (μ + ν) := by
  intro i
  obtain ⟨m,hm⟩ := hμ i
  obtain ⟨n,hn⟩ := hν i
  exact ⟨m+n, by simp [hm, hn]⟩

/-- A central character contains at most one dominant-integral highest weight. -/
lemma dominant_eq_of_centralCharacter_eq {μ ν : H →ₗ[K] K}
    (hμ : DominantIntegral H Δ μ) (hν : DominantIntegral H Δ ν)
    (hc : centralCharacter H Δ μ = centralCharacter H Δ ν) : μ = ν := by
  obtain ⟨g,hg⟩ := (Center.centralCharacter_eq_iff_weylDotOrbit H Δ μ ν).mp hc
  let w : simpleReflectionGroup H Δ := ⟨g.val, by
    rw [simpleReflectionGroup_eq_weylGroup]
    exact g.property⟩
  have hshift : w • (ν + rho H Δ) = μ + rho H Δ := by
    change g.val.weightEquiv (ν + rho H Δ) = μ + rho H Δ
    exact eq_add_of_sub_eq hg
  have hμr := dominantIntegral_add H Δ hμ (rho_dominantIntegral H Δ)
  have hνr := dominantIntegral_add H Δ hν (rho_dominantIntegral H Δ)
  have hlo := dominantIntegral_weylBounded H Δ _ hνr w
  rw [hshift] at hlo
  have hhi := dominantIntegral_weylBounded H Δ _ hμr w⁻¹
  have hinv : w⁻¹ • (μ + rho H Δ) = ν + rho H Δ := by
    rw [← hshift, inv_smul_smul]
  rw [hinv] at hhi
  exact add_right_cancel (weightLE_antisymm Δ.linearIndepOn_root hlo hhi)

variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [Module.Finite K M]

/-- Central characters act on every highest-weight vector by its highest weight. -/
lemma central_smul_highest (μ : H →ₗ[K] K) {v : M}
    (hv : HighestWeightQuotient.IsHighestWeight H (nPos H Δ) μ v)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    z.val • v = centralCharacter H Δ μ z • v := by
  let f := HighestWeightQuotient.lift H (nPos H Δ) μ hv
  have hf : f (Verma.generator H Δ μ) = v := HighestWeightQuotient.lift_generator _ _ _ _
  calc
    z.val • v = f (z.val • Verma.generator H Δ μ) := by rw [map_smul, hf]
    _ = f (centralCharacter H Δ μ z • Verma.generator H Δ μ) :=
      congrArg f (Center.central_smul_generator H Δ μ z)
    _ = centralCharacter H Δ μ z • v := by
      exact ((f.restrictScalars K).map_smul _ _).trans
        (congrArg (fun w => centralCharacter H Δ μ z • w) hf)

/-- Every nonzero finite-dimensional quotient of a Verma module is simple. -/
lemma isSimple_of_verma_surjective [Nontrivial M] (μ : H →ₗ[K] K)
    (f : Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] M)
    (hf : Function.Surjective f) : IsSimpleModule (UniversalEnvelopingAlgebra K L) M := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := Verma.Space H Δ μ)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := Verma.Space H Δ μ)
  let v₀ := f (Verma.generator H Δ μ)
  have hv₀ : v₀ ≠ 0 := by
    intro hz
    have hf0 : f = 0 := HighestWeightQuotient.hom_ext H (nPos H Δ) μ hz
    obtain ⟨v,hv⟩ := exists_ne (0 : M)
    obtain ⟨w,rfl⟩ := hf v
    exact hv (by rw [hf0]; rfl)
  have hvhighest : HighestWeightQuotient.IsHighestWeight H (nPos H Δ) μ v₀ := by
    constructor
    · intro x
      change UniversalEnvelopingAlgebra.ι K (x : L) • f (Verma.generator H Δ μ) = 0
      rw [← map_smul, HighestWeightQuotient.positive_generator, map_zero]
    · intro x
      change UniversalEnvelopingAlgebra.ι K (x : L) • f (Verma.generator H Δ μ) = _
      rw [← map_smul, HighestWeightQuotient.cartan_generator]
      exact (f.restrictScalars K).map_smul _ _
  have hμ := dominantIntegral_of_finite_highestWeight H Δ μ hv₀ hvhighest
  apply (isSimpleModule_iff _ _).mpr
  constructor
  intro N
  by_cases hN : N = ⊥
  · exact Or.inl hN
  right
  let : Module.Finite K N := Module.Finite.of_injective (N.subtype.restrictScalars K) N.subtype_injective
  let : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hN
  obtain ⟨ν,v,hv,hhighest⟩ := (BGG.isInCategoryO_of_finite H (nPos H Δ) (M := N)).exists_highestWeightVector H Δ
  have hν := dominantIntegral_of_finite_highestWeight H Δ ν hv hhighest
  have hvM : (v : M) ≠ 0 := fun he => hv (Subtype.ext he)
  have hcc : centralCharacter H Δ μ = centralCharacter H Δ ν := by
    apply AlgHom.ext
    intro z
    apply smul_left_injective K hvM
    calc
      centralCharacter H Δ μ z • (v : M) = z.val • (v : M) :=
        (Center.central_smul_of_surjective H Δ μ f hf z v).symm
      _ = centralCharacter H Δ ν z • (v : M) :=
        congrArg Subtype.val (central_smul_highest H Δ ν hhighest z)
  have heq : μ = ν := dominant_eq_of_centralCharacter_eq H Δ hμ hν hcc
  subst ν
  have hvw : (v : M) ∈ LieModule.weightSpace M μ := by
    rw [LieModule.mem_weightSpace]
    intro x
    exact congrArg Subtype.val (hhighest.2 x)
  obtain ⟨w,hw,hfw⟩ := exists_weight_preimage (Verma.weightSemisimple H Δ μ)
    ((envelopingLinearMapToLie f).restrictLie H) hf μ hvw
  change w ∈ (LieModule.weightSpace (Verma.Space H Δ μ) μ).toSubmodule at hw
  rw [Verma.highestWeightSpace_eq_span] at hw
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hw
  have hcv : c • v₀ = (v : M) := by
    change c • f (Verma.generator H Δ μ) = _
    exact ((f.restrictScalars K).map_smul c (Verma.generator H Δ μ)).symm.trans
      ((congrArg f hc).trans hfw)
  have hcn : c ≠ 0 := by intro hz; exact hvM (by rw [← hcv, hz, zero_smul])
  have hvN : v₀ ∈ N := by
    have hh := (N.restrictScalars K).smul_mem c⁻¹ v.property
    rw [← hcv, smul_smul, inv_mul_cancel₀ hcn, one_smul] at hh
    exact hh
  have hcyc : Submodule.span (UniversalEnvelopingAlgebra K L) {v₀} = ⊤ := by
    have he := congrArg (Submodule.map f) (HighestWeightQuotient.cyclic H (nPos H Δ) μ)
    simpa only [Submodule.map_span, Set.image_singleton, Submodule.map_top,
      LinearMap.range_eq_top.mpr hf] using he
  apply top_unique
  rw [← hcyc]
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvN)

end BGG.FiniteRepresentation

