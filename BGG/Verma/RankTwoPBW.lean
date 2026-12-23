import BGG.Verma.RankTwoShapovalov
import BGG.Verma.Hom
import BGG.Center.DotOrbit

/-! PBW transport and genuine weights of the two rank-two vectors. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance] lieRingModule lieModule
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "G" => generatorBasis H Δ

/-- The first actual vector has highest-weight independent negative PBW coordinates. -/
theorem pbwEquiv_rankTwoFirst (μ : H →ₗ[K] K) (i j : Δ.support) :
    pbwEquiv H Δ μ (rankTwoFirst H Δ μ i j) =
      UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i) *
        UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ j) := by
  apply (pbwEquiv H Δ μ).symm.injective
  rw [LinearEquiv.symm_apply_apply, pbwEquiv_symm_apply, map_mul,
    PBW.envelopingMap_iota, PBW.envelopingMap_iota, mul_smul]
  change rankTwoFirst H Δ μ i j = ⁅(G).f i, ⁅(G).f j, generator H Δ μ⁆⁆
  rw [rankTwoFirst, show (1 : ℕ) = 0+1 from rfl, Center.lowerVector_succ,
    Center.lowerVector_zero]

/-- The commutator vector also has highest-weight independent negative PBW coordinates. -/
theorem pbwEquiv_rankTwoSecond (μ : H →ₗ[K] K) (i j : Δ.support) :
    pbwEquiv H Δ μ (rankTwoSecond H Δ μ i j) =
      UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ j) *
        UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i) -
      UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i) *
        UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ j) := by
  rw [rankTwoSecond, map_sub, pbwEquiv_rankTwoFirst, pbwEquiv_rankTwoFirst]

/-- Changing the highest weight transports the actual two-vector family without changing coefficients. -/
theorem rankTwoFamily_transport (μ ν : H →ₗ[K] K) (i j : Δ.support) (r : Fin 2) :
    ((pbwEquiv H Δ μ).trans (pbwEquiv H Δ ν).symm)
      (rankTwoFamily H Δ μ i j r) = rankTwoFamily H Δ ν i j r := by
  apply (pbwEquiv H Δ ν).injective
  change (pbwEquiv H Δ ν) ((pbwEquiv H Δ ν).symm
    ((pbwEquiv H Δ μ) (rankTwoFamily H Δ μ i j r))) = _
  rw [LinearEquiv.apply_symm_apply]
  fin_cases r
  · change (pbwEquiv H Δ μ) (rankTwoFirst H Δ μ i j) =
      (pbwEquiv H Δ ν) (rankTwoFirst H Δ ν i j)
    rw [pbwEquiv_rankTwoFirst, pbwEquiv_rankTwoFirst]
  · change (pbwEquiv H Δ μ) (rankTwoSecond H Δ μ i j) =
      (pbwEquiv H Δ ν) (rankTwoSecond H Δ ν i j)
    rw [pbwEquiv_rankTwoSecond, pbwEquiv_rankTwoSecond]

/-- The first vector has the genuine Cartan weight mu-alpha_i-alpha_j. -/
theorem rankTwoFirst_weight (μ : H →ₗ[K] K) (i j : Δ.support) (h : H) :
    ⁅h, rankTwoFirst H Δ μ i j⁆ =
      (μ - (G).baseSupp i - (G).baseSupp j) h • rankTwoFirst H Δ μ i j := by
  have hf : ⁅(h : L), (G).f i⁆ = -((G).baseSupp i h) • (G).f i := by
    have hh := (G).baseSupp_apply_smul_f i h
    change (G).baseSupp i h • (G).f i = -⁅(h : L), (G).f i⁆ at hh
    simpa only [neg_neg, neg_smul] using congrArg (fun x : L => -x) hh.symm
  change ⁅(h : L), rankTwoFirst H Δ μ i j⁆ = _
  rw [rankTwoFirst, leibniz_lie, hf, smul_lie,
    Center.lowerVector_weight, lie_smul, ← add_smul]
  congr 1
  simp only [Nat.cast_one, one_mul, LinearMap.sub_apply]
  ring

/-- The commutator vector has the same genuine Cartan weight. -/
theorem rankTwoSecond_weight (μ : H →ₗ[K] K) (i j : Δ.support) (h : H) :
    ⁅h, rankTwoSecond H Δ μ i j⁆ =
      (μ - (G).baseSupp i - (G).baseSupp j) h • rankTwoSecond H Δ μ i j := by
  have he : μ - (G).baseSupp j - (G).baseSupp i = μ - (G).baseSupp i - (G).baseSupp j := by abel
  rw [rankTwoSecond, lie_sub, rankTwoFirst_weight, rankTwoFirst_weight, he, smul_sub]

/-- The Gram matrix at rho proves independence in one actual Verma module. -/
theorem rankTwoFamily_rho_independent (i j : Δ.support) (hij : i ≠ j)
    (hijCartan : (G).baseSupp j ((G).h' i) = -1)
    (hjiCartan : (G).baseSupp i ((G).h' j) = -1) :
    LinearIndependent K (rankTwoFamily H Δ (Center.rho H Δ) i j) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc r
  have h1 := congrArg (fun x => shapovalovBilin H Δ (Center.rho H Δ)
    (rankTwoFirst H Δ (Center.rho H Δ) i j) x) hc
  have h2 := congrArg (fun x => shapovalovBilin H Δ (Center.rho H Δ)
    (rankTwoSecond H Δ (Center.rho H Δ) i j) x) hc
  simp [Fin.sum_univ_two, rankTwoFamily, map_add, map_smul,
    rankTwo_pair_first_first H Δ _ i j hij hijCartan,
    rankTwo_pair_first_second H Δ _ i j hij hijCartan,
    rankTwo_pair_second_first H Δ _ i j hij hijCartan,
    rankTwo_pair_second_second H Δ _ i j hij hijCartan hjiCartan,
    Center.rho_coroot] at h1 h2
  fin_cases r
  · change c 0 = 0
    linear_combination (2/3:K)*h1+(1/3:K)*h2
  · change c 1 = 0
    linear_combination (1/3:K)*h1+(2/3:K)*h2

/-- PBW transport proves independence for every highest weight, including singular Gram specializations. -/
theorem rankTwoFamily_independent (μ : H →ₗ[K] K) (i j : Δ.support) (hij : i ≠ j)
    (hijCartan : (G).baseSupp j ((G).h' i) = -1)
    (hjiCartan : (G).baseSupp i ((G).h' j) = -1) :
    LinearIndependent K (rankTwoFamily H Δ μ i j) := by
  let e := (pbwEquiv H Δ (Center.rho H Δ)).trans (pbwEquiv H Δ μ).symm
  have hi := (rankTwoFamily_rho_independent H Δ i j hij hijCartan hjiCartan).map'
    e.toLinearMap e.ker
  have he : (fun r => e (rankTwoFamily H Δ (Center.rho H Δ) i j r)) =
      rankTwoFamily H Δ μ i j := funext (rankTwoFamily_transport H Δ _ μ i j)
  change LinearIndependent K (fun r => e (rankTwoFamily H Δ (Center.rho H Δ) i j r)) at hi
  rwa [he] at hi

end BGG.Verma
