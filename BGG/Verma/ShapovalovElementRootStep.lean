import BGG.Verma.RootWallDensity

/-! Root arithmetic for the normalized Shapovalov-element induction. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "G" => generatorBasis H Δ
local notation "P" => rootSystem H

/-- A nonsimple positive root has a height-decreasing simple reflection with a positive integer pairing. -/
theorem shapovalov_root_descent (γ : H.root) (hγ : Δ.IsPos γ) (hns : γ ∉ Δ.support) :
    ∃ (i : Δ.support) (p : ℕ), 0 < p ∧
      Δ.IsPos ((P).reflectionPerm i γ) ∧
      Δ.height ((P).reflectionPerm i γ) < Δ.height γ ∧
      (P).root γ = (P).root ((P).reflectionPerm i γ) + (p : K) • (P).root i ∧
      (P).root γ ((G).h' i) = (p : K) := by
  obtain ⟨j,hj,hz⟩ := hγ.exists_mem_support_pos_pairingIn
  rw [(P).zero_lt_pairingIn_iff'] at hz
  let i : Δ.support := ⟨j,hj⟩
  let z : ℤ := (P).pairingIn ℤ γ j
  have hzpos : 0 < z := hz
  have hne : γ ≠ j := fun he => hns (he ▸ hj)
  have hb : Δ.IsPos ((P).reflectionPerm j γ) := hγ.reflectionPerm hj hne
  have hrootZ : (P).root ((P).reflectionPerm j γ) = (P).root γ + (-z) • (P).root j := by
    rw [(P).root_reflectionPerm, (P).reflection_apply_root' ℤ]
    simp only [z, neg_smul, sub_eq_add_neg]
  have hheight := Δ.height_add_zsmul hrootZ
  rw [Δ.height_one_of_mem_support hj] at hheight
  have hnat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hzpos.le
  have hpK : (z.toNat : K) = (P).root γ ((G).h' i) := by
    rw [← Int.cast_natCast, hnat]
    change algebraMap ℤ K ((P).pairingIn ℤ γ j) = _
    rw [(P).algebraMap_pairingIn]
    have hc : ((P).coroot i : H) = (G).h' i := (Subtype.ext (generatorBasis_h H Δ i)).symm
    rw [← hc]
    rfl
  refine ⟨i,z.toNat,by omega,hb,?_,?_,hpK.symm⟩
  · change Δ.height ((P).reflectionPerm j γ) < Δ.height γ
    simp only [smul_eq_mul, mul_one, Int.cast_id] at hheight
    omega
  · rw [(P).root_reflectionPerm, (P).reflection_apply_root]
    have hp : (P).pairing γ i = (z.toNat : K) := by
      rw [hpK]
      have hc : ((P).coroot i : H) = (G).h' i := (Subtype.ext (generatorBasis_h H Δ i)).symm
      rw [← hc]
      rfl
    rw [hp]
    abel

/-- Simple dot reflection carries a root wall to the reflected root wall. -/
theorem shapovalov_reflected_wall (γ : H.root) (i : Δ.support) (r : ℕ)
    (lam : H →ₗ[K] K) (hwall : (lam + Center.rho H Δ) ((P).coroot γ) = (r : K)) :
    (Center.simpleDotWeight H Δ i lam + Center.rho H Δ)
      ((P).coroot ((P).reflectionPerm i γ)) = (r : K) := by
  have he := shifted_coroot_dotAction H Δ (RootPairing.Equiv.reflection P i) lam γ
  rw [Center.dotAction_simpleReflection] at he
  exact he.trans hwall

/-- The two simple-coroot exponents in the reflection diamond are q-1 and q+rp-1. -/
theorem shapovalov_reflected_parameters (γ : H.root) (i : Δ.support) (r p q : ℕ)
    (hpair : (P).root γ ((G).h' i) = (p : K))
    (lam : H →ₗ[K] K) (hhalf : (lam + Center.rho H Δ) ((G).h' i) = -(q : K)) :
    let β := (P).reflectionPerm i γ
    let μ := Center.simpleDotWeight H Δ i lam
    μ ((G).h' i) = (q : K)-1 ∧
      (μ - (r : K) • (P).root β) ((G).h' i) = (q : K)+(r : K)*(p : K)-1 := by
  have hroot : (P).root ((P).reflectionPerm i γ) ((G).h' i) = -(p : K) := by
    rw [(P).root_reflectionPerm, (P).reflection_apply_root]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    have hc : ((P).coroot i : H) = (G).h' i := (Subtype.ext (generatorBasis_h H Δ i)).symm
    have hpi : (P).pairing γ i = (p : K) := by rw [← hpair, ← hc]; rfl
    have hii : (P).root i ((G).h' i) = (2 : K) := by
      rw [← hc]
      exact (P).root_coroot_two i
    rw [hpair,hpi,hii]
    ring
  have hμ : Center.simpleDotWeight H Δ i lam ((G).h' i) = (q : K)-1 := by
    letI : IsAddTorsionFree L := .of_isTorsionFree K L
    rw [Center.simpleDotWeight, LinearMap.sub_apply, LinearMap.smul_apply,
      (G).baseSupp_apply_h']
    have hii : ((G).A i i : K) = 2 := by exact_mod_cast (G).A_diag_eq_two i
    rw [hii]
    simp only [LinearMap.add_apply, Center.rho_coroot] at hhalf
    linear_combination -hhalf
  dsimp only
  exact ⟨hμ,by rw [LinearMap.sub_apply, LinearMap.smul_apply,hμ,hroot]; ring⟩

/-- The two endpoints of the root pair reflect back to the original wall pair. -/
theorem shapovalov_reflected_endpoints (γ : H.root) (i : Δ.support) (r : ℕ)
    (lam : H →ₗ[K] K) (hwall : (lam + Center.rho H Δ) ((P).coroot γ) = (r : K)) :
    let β := (P).reflectionPerm i γ
    let μ := Center.simpleDotWeight H Δ i lam
    Center.simpleDotWeight H Δ i μ = lam ∧
      Center.simpleDotWeight H Δ i (μ - (r : K) • (P).root β) = lam - (r : K) • (P).root γ := by
  dsimp only
  refine ⟨simpleDotWeight_involutive H Δ i lam,?_⟩
  have he := simpleDot_rootDot H Δ i γ lam
  rw [rootDotWeight_eq,shapovalov_reflected_wall H Δ γ i r lam hwall,
    rootDotWeight_eq,hwall] at he
  rw [he,simpleDotWeight_involutive]

end BGG.Verma
