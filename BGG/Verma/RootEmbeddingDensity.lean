import BGG.Verma.RaisingMatrix
import BGG.Verma.RootWallDensity

/-! Humphreys 4.7: positive-root Verma embeddings for arbitrary highest weights by root-wall density. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
attribute [local instance] lieRingModule lieModule

/-- Simple raising equations on an actual weight vector imply every highest-weight relation. -/
theorem isHighestWeight_of_simple_raising (μ χ : H →ₗ[K] K)
    (v : LieModule.weightSpace (Space H Δ μ) χ)
    (hv : ∀ i : Δ.support, UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e i) •
      (v : Space H Δ μ) = 0) :
    HighestWeightQuotient.IsHighestWeight H (nPos H Δ) χ (v : Space H Δ μ) := by
  constructor
  · intro x
    change ⁅(x : L),(v : Space H Δ μ)⁆ = 0
    have hx : (x : L) ∈ LieSubalgebra.lieSpan K L (Set.range (generatorBasis H Δ).e) := x.property
    generalize hxv : (x : L) = y at hx ⊢
    clear hxv x
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem y hy => obtain ⟨i,rfl⟩ := hy; exact hv i
    | zero => exact zero_lie _
    | add x y _ _ hx hy => rw [add_lie,hx,hy,add_zero]
    | smul r x _ hx => rw [smul_lie,hx,smul_zero]
    | lie x y _ _ hx hy => rw [lie_lie,hx,hy,lie_zero,lie_zero,sub_zero]
  · exact (LieModule.mem_weightSpace _ _).mp v.property

/-- Actual Verma embeddings give nonzero kernels of the finite raising matrix. -/
theorem raisingMatrix_kernel_of_embeds (μ ν : H →ₗ[K] K)
    (he : Embeds H Δ (μ+ν) μ) :
    ∃ c : RaisingWords H Δ ν → K, c ≠ 0 ∧
      ((raisingMatrix H Δ ν).map (MvPolynomial.aeval (fun i => μ ((generatorBasis H Δ).h' i)))).mulVec c = 0 := by
  obtain ⟨f,hf⟩ := he
  let v := f (generator H Δ (μ+ν))
  have hv0 : v ≠ 0 := by
    intro hz
    exact generator_ne_zero H Δ (μ+ν) (hf (hz.trans (map_zero f).symm))
  have hw : v ∈ LieModule.weightSpace (Space H Δ μ) (μ+ν) := by
    rw [LieModule.mem_weightSpace]
    intro h
    change UniversalEnvelopingAlgebra.ι K (h : L) • f (generator H Δ (μ+ν)) = _
    rw [← map_smul,HighestWeightQuotient.cartan_generator]
    exact (f.restrictScalars K).map_smul _ _
  let v' : LieModule.weightSpace (Space H Δ μ) (μ+ν) := ⟨v,hw⟩
  let c := (raisingInput H Δ μ ν).symm v'
  have hc : raisingInput H Δ μ ν c = v' := LinearEquiv.apply_symm_apply _ _
  refine ⟨c,?_,?_⟩
  · intro hzero
    apply hv0
    have hz := hc.symm
    rw [hzero,map_zero] at hz
    exact congrArg Subtype.val hz
  · rw [raisingMatrix_kernel_iff,hc]
    intro i
    change UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e i) • f (generator H Δ (μ+ν)) = 0
    rw [← map_smul]
    have hi : (generatorBasis H Δ).e i ∈ nPos H Δ := LieSubalgebra.subset_lieSpan ⟨i,rfl⟩
    rw [HighestWeightQuotient.positive_generator H (nPos H Δ) (μ+ν) ⟨_,hi⟩,map_zero]

/-- Every nonzero finite raising kernel produces an actual injective Verma homomorphism. -/
theorem embeds_of_raisingMatrix_kernel (μ ν : H →ₗ[K] K)
    (c : RaisingWords H Δ ν → K) (hc : c ≠ 0)
    (hk : ((raisingMatrix H Δ ν).map
      (MvPolynomial.aeval (fun i => μ ((generatorBasis H Δ).h' i)))).mulVec c = 0) :
    Embeds H Δ (μ+ν) μ := by
  let v := raisingInput H Δ μ ν c
  have hv0 : (v : Space H Δ μ) ≠ 0 := by
    intro hz
    apply hc
    apply (raisingInput H Δ μ ν).injective
    apply Subtype.ext
    simpa only [map_zero,LieSubmodule.coe_zero] using hz
  have hv := isHighestWeight_of_simple_raising H Δ μ (μ+ν) v
    ((raisingMatrix_kernel_iff H Δ μ ν c).mp hk)
  let f := HighestWeightQuotient.lift H (nPos H Δ) (μ+ν) hv
  have hf : f ≠ 0 := by
    intro hz
    apply hv0
    have he := LinearMap.congr_fun hz (generator H Δ (μ+ν))
    simpa only [f,HighestWeightQuotient.lift_generator,LinearMap.zero_apply] using he
  exact ⟨f,hom_injective H Δ f hf⟩

/-- Every positive root gives the actual Verma embedding on its nonnegative shifted integral walls. -/
theorem embeds_positive_root (lam : H →ₗ[K] K) (a : H.root) (ha : Δ.IsPos a)
    (n : ℕ) (hn : (lam + Center.rho H Δ) ((rootSystem H).coroot a) = (n : K)) :
    Embeds H Δ (lam - (n : K) • (rootSystem H).root a) lam := by
  have hcoord (μ : H →ₗ[K] K) : Center.weightCoordinates H Δ μ =
      (fun i => μ ((generatorBasis H Δ).h' i)) := by
    funext i
    exact congrArg μ (Center.cartanBasis_apply H Δ i)
  let ν := -((n : K) • (rootSystem H).root a)
  obtain ⟨c,hc,hk⟩ := polynomial_matrix_kernel_on_root_wall H Δ (raisingMatrix H Δ ν) a (n : ℤ)
    (by
      intro μ hμ hw
      have he := embeds_positive_root_of_integral H Δ μ hμ a ha n (by simpa using hw)
      have he' : Embeds H Δ (μ+ν) μ := by simpa only [ν,sub_eq_add_neg] using he
      simpa only [hcoord] using
        raisingMatrix_kernel_of_embeds H Δ μ ν he') lam (by simpa using hn)
  have he := embeds_of_raisingMatrix_kernel H Δ lam ν c hc (by
    simpa only [hcoord] using hk)
  simpa only [ν,sub_eq_add_neg] using he

/-- The arbitrary-weight embedding is stated in terms of the actual root dot reflection. -/
theorem embeds_rootDot_of_nat (lam : H →ₗ[K] K) (a : H.root) (ha : Δ.IsPos a)
    (n : ℕ) (hn : (lam + Center.rho H Δ) ((rootSystem H).coroot a) = (n : K)) :
    Embeds H Δ (Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) a) lam) lam := by
  rw [rootDotWeight_eq,hn]
  exact embeds_positive_root H Δ lam a ha n hn

end BGG.Verma

