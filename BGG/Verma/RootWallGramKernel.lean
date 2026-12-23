import BGG.Verma.RootEmbeddingDensity
import BGG.Verma.ShapovalovMatrix

/-! Actual root-wall embeddings give the required lower bound on every finite Gram kernel. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
attribute [local instance] lieRingModule lieModule

/-- Restrict an actual Verma homomorphism to one common Cartan weight. -/
def homOnWeightSpace {μ lam : H →ₗ[K] K}
    (f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] Space H Δ lam) (χ : H →ₗ[K] K) :
    LieModule.weightSpace (Space H Δ μ) χ →ₗ[K] LieModule.weightSpace (Space H Δ lam) χ where
  toFun v := ⟨f v, by
    rw [LieModule.mem_weightSpace]
    intro h
    change UniversalEnvelopingAlgebra.ι K (h : L) • f v = _
    rw [← map_smul]
    have hv := (LieModule.mem_weightSpace _ _).mp v.property h
    change UniversalEnvelopingAlgebra.ι K (h : L) • (v : Space H Δ μ) = _ at hv
    rw [hv]
    exact (f.restrictScalars K).map_smul _ _⟩
  map_add' v w := Subtype.ext (f.map_add _ _)
  map_smul' c v := Subtype.ext ((f.restrictScalars K).map_smul _ _)

/-- Restricting an actual injective map to a weight space preserves injectivity. -/
theorem homOnWeightSpace_injective {μ lam : H →ₗ[K] K}
    (f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] Space H Δ lam)
    (hf : Function.Injective f) (χ : H →ₗ[K] K) :
    Function.Injective (homOnWeightSpace H Δ f χ) := by
  intro v w he
  exact Subtype.ext (hf (congrArg Subtype.val he))

/-- An embedding between different highest weights has proper image and hence lies in the maximal submodule. -/
theorem hom_range_le_maximal_of_ne {μ lam : H →ₗ[K] K}
    (f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] Space H Δ lam)
    (hf : Function.Injective f) (hne : μ ≠ lam) : f.range ≤ maximalSubmodule H Δ lam := by
  apply proper_le_maximalSubmodule H Δ lam
  intro htop
  have hs : Function.Surjective f := LinearMap.range_eq_top.mp htop
  exact hne (highestWeight_eq_of_equiv H Δ (LinearEquiv.ofBijective f ⟨hf,hs⟩))

variable [IsAlgClosed K]

/-- The coordinate vector of a weight vector in the maximal submodule belongs to the actual Gram kernel. -/
theorem weightShapovalovMatrix_mulVec_eq_zero (lam ν : H →ₗ[K] K)
    (v : LieModule.weightSpace (Space H Δ lam) (lam+ν))
    (hv : (v : Space H Δ lam) ∈ maximalSubmodule H Δ lam) :
    (weightShapovalovMatrix H Δ lam ν).mulVec ((weightWordBasis H Δ lam ν).equivFun v) = 0 := by
  classical
  let b := weightWordBasis H Δ lam ν
  let B := (shapovalovBilin H Δ lam).restrict
    (LieModule.weightSpace (Space H Δ lam) (lam+ν)).toSubmodule
  have hz (i : WeightWords H Δ ν) : B (b i) v = 0 := by
    change shapovalovBilin H Δ lam (b i) v = 0
    rw [shapovalovBilin_symmetric]
    exact (weight_mem_maximal_iff H Δ lam (lam+ν) v).mp hv (b i)
  funext i
  have he := B.apply_eq_dotProduct_toMatrix_mulVec b (b i) v
  simpa only [Basis.repr_self,Finsupp.single_eq_pi_single,single_dotProduct,
    Basis.equivFun_apply,hz,one_mul,Pi.zero_apply,b,B,weightShapovalovMatrix] using he.symm

/-- Every proper Verma embedding injects each source weight space into the target's Gram kernel. -/
theorem finrank_weight_le_gram_kernel {μ lam : H →ₗ[K] K}
    (f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] Space H Δ lam)
    (hf : Function.Injective f) (hne : μ ≠ lam) (ν : H →ₗ[K] K) :
    finrank K (LieModule.weightSpace (Space H Δ μ) (lam+ν)) ≤
      finrank K (weightShapovalovMatrix H Δ lam ν).mulVecLin.ker := by
  let g := (weightWordBasis H Δ lam ν).equivFun.toLinearMap.comp
    (homOnWeightSpace H Δ f (lam+ν))
  have hg (v : LieModule.weightSpace (Space H Δ μ) (lam+ν)) :
      g v ∈ (weightShapovalovMatrix H Δ lam ν).mulVecLin.ker := by
    apply weightShapovalovMatrix_mulVec_eq_zero H Δ lam ν
    exact hom_range_le_maximal_of_ne H Δ f hf hne ⟨v,rfl⟩
  let g' := g.codRestrict _ hg
  have hgi : Function.Injective g' := by
    intro v w he
    apply homOnWeightSpace_injective H Δ f hf (lam+ν)
    apply (weightWordBasis H Δ lam ν).equivFun.injective
    exact congrArg Subtype.val he
  exact g'.finrank_le_finrank_of_injective hgi

/-- Every positive integral root wall forces the precise partition-number lower bound on the Gram kernel. -/
theorem root_wall_gram_kernel_lower_bound (lam ν : H →ₗ[K] K) (a : H.root) (ha : Δ.IsPos a)
    (r : ℕ) (hr : 0 < r)
    (hwall : (lam + Center.rho H Δ) ((rootSystem H).coroot a) = (r : K)) :
    negativePartition H Δ (ν + (r : K) • (rootSystem H).root a) ≤
      finrank K (weightShapovalovMatrix H Δ lam ν).mulVecLin.ker := by
  obtain ⟨f,hf⟩ := embeds_positive_root H Δ lam a ha r hwall
  have hne : lam - (r : K) • (rootSystem H).root a ≠ lam := by
    intro he
    have hz : (r : K) • (rootSystem H).root a = 0 := sub_eq_self.mp he
    exact (smul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)) ((rootSystem H).ne_zero a)) hz
  have hh := finrank_weight_le_gram_kernel H Δ f hf hne ν
  have hd := character_formula H Δ (lam - (r : K) • (rootSystem H).root a) (lam+ν)
  have hw : lam + ν - (lam - (r : K) • (rootSystem H).root a) =
      ν + (r : K) • (rootSystem H).root a := by abel
  rw [hw] at hd
  change finrank K (LieModule.weightSpace (Space H Δ (lam - (r : K) • (rootSystem H).root a))
    (lam+ν)) = _ at hd
  rwa [hd] at hh

end BGG.Verma



