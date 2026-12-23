import BGG.Center.DotOrbit
import BGG.Weight.Order
import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear

/-! An actual invariant quadratic polynomial has nonzero slope along rho on every strict positive-root difference. -/
noncomputable section
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical BigOperators
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L]

/-- The actual finite coroot-sum bilinear form, with no order on the ground field. -/
def quadraticPolar : LinearMap.BilinForm K (H →ₗ[K] K) := (rootSystem H).RootForm

/-- The polar form is the genuine sum over all coroot evaluations. -/
theorem quadraticPolar_apply (x y : H →ₗ[K] K) :
    quadraticPolar H x y = ∑ a : H.root, x ((rootSystem H).coroot a) * y ((rootSystem H).coroot a) :=
  (rootSystem H).rootForm_apply_apply x y

/-- The actual quadratic value associated to the coroot sum. -/
def quadraticValue (x : H →ₗ[K] K) : K := quadraticPolar H x x

/-- The quadratic value is the sum of the actual coroot-coordinate squares. -/
theorem quadraticValue_apply (x : H →ₗ[K] K) :
    quadraticValue H x = ∑ a : H.root, x ((rootSystem H).coroot a)^2 := by
  simp only [quadraticValue,quadraticPolar_apply,pow_two]

/-- Symmetry comes from the actual finite sum. -/
theorem quadraticPolar_symm (x y : H →ₗ[K] K) : quadraticPolar H x y = quadraticPolar H y x :=
  (rootSystem H).rootForm_symmetric.eq x y

/-- Every actual root automorphism permutes the coroot summands. -/
theorem quadraticPolar_weightEquiv (g : (rootSystem H).Aut) (x y : H →ₗ[K] K) :
    quadraticPolar H (g.weightEquiv x) (g.weightEquiv y) = quadraticPolar H x y := by
  rw [quadraticPolar_apply,quadraticPolar_apply]
  calc
    _ = ∑ a : H.root, (g.weightEquiv x) ((rootSystem H).coroot (g.indexEquiv a)) *
        (g.weightEquiv y) ((rootSystem H).coroot (g.indexEquiv a)) :=
      (Equiv.sum_comp g.indexEquiv _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      change (rootSystem H).coroot' (g.indexEquiv a) (g.weightEquiv x) *
          (rootSystem H).coroot' (g.indexEquiv a) (g.weightEquiv y) =
        (rootSystem H).coroot' a x * (rootSystem H).coroot' a y
      rw [g.coroot'_weightEquiv,g.coroot'_weightEquiv]

/-- In particular the genuine quadratic polynomial is Weyl invariant. -/
theorem quadraticValue_weightEquiv (g : (rootSystem H).Aut) (x : H →ₗ[K] K) :
    quadraticValue H (g.weightEquiv x) = quadraticValue H x :=
  quadraticPolar_weightEquiv H g x x

variable (Δ : (rootSystem H).Base)

/-- The shifted quadratic function is invariant under each actual simple dot reflection. -/
theorem quadraticValue_simpleDot_shift (i : Δ.support) (μ : H →ₗ[K] K) :
    quadraticValue H (simpleDotWeight H Δ i μ + rho H Δ) = quadraticValue H (μ + rho H Δ) := by
  rw [← dotAction_simpleReflection]
  simp only [dotAction,sub_add_cancel]
  exact quadraticValue_weightEquiv H _ _

/-- The polar rho value on a simple root equals half of its actual root length. -/
theorem quadraticPolar_root_rho (i : Δ.support) :
    2 * quadraticPolar H ((rootSystem H).root i) (rho H Δ) =
      quadraticPolar H ((rootSystem H).root i) ((rootSystem H).root i) := by
  have hc : (rootSystem H).coroot i = (generatorBasis H Δ).h' i :=
    (Subtype.ext (generatorBasis_h H Δ i)).symm
  have hrho : (rootSystem H).reflection i (rho H Δ) = rho H Δ - (rootSystem H).root i := by
    rw [RootPairing.reflection_apply]
    change rho H Δ - (rho H Δ ((rootSystem H).coroot i)) • (rootSystem H).root i = _
    rw [hc,rho_coroot,one_smul]
  have he := (rootSystem H).rootForm_reflection_reflection_apply i ((rootSystem H).root i) (rho H Δ)
  rw [RootPairing.reflection_apply_self,hrho] at he
  change quadraticPolar H (-((rootSystem H).root i)) (rho H Δ - (rootSystem H).root i) =
    quadraticPolar H ((rootSystem H).root i) (rho H Δ) at he
  simp only [map_neg,map_sub,LinearMap.neg_apply] at he
  linear_combination -he

/-- Each actual root length is the image of a strictly positive integer, supplied by
its crystallographic coroot-coordinate square sum. -/
theorem quadratic_root_length_pos (a : H.root) :
    ∃ n : ℤ, 0 < n ∧ (n : K) = quadraticPolar H ((rootSystem H).root a) ((rootSystem H).root a) := by
  obtain ⟨n,hn,he⟩ := ((rootSystem H).posRootForm ℤ).exists_pos_eq a
  exact ⟨n,hn,he⟩

/-- A nonzero natural simple-root combination has nonzero quadratic rho slope. -/
theorem quadraticSlope_ne_zero_of_nat_sum (δ : H →ₗ[K] K) (c : Δ.support → ℕ)
    (hc : ∃ i, c i ≠ 0)
    (hδ : δ = ∑ i : Δ.support, (c i : K) • (rootSystem H).root i) :
    2 * quadraticPolar H δ (rho H Δ) ≠ 0 := by
  choose d hd hde using fun i : Δ.support => quadratic_root_length_pos H i
  let z : ℤ := ∑ i : Δ.support, (c i : ℤ) * d i
  have hz : 0 < z := by
    apply Finset.sum_pos' (fun i _ => mul_nonneg (Int.natCast_nonneg _) (hd i).le)
    obtain ⟨i,hi⟩ := hc
    exact ⟨i,Finset.mem_univ i,mul_pos (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hi)) (hd i)⟩
  have he : 2 * quadraticPolar H δ (rho H Δ) = (z : K) := by
    rw [hδ,map_sum,LinearMap.sum_apply,Finset.mul_sum]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    simp only [z,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      2 * ((c i : K) * quadraticPolar H ((rootSystem H).root i) (rho H Δ)) =
          (c i : K) * (2 * quadraticPolar H ((rootSystem H).root i) (rho H Δ)) := by ring
      _ = _ := by rw [quadraticPolar_root_rho,← hde i]
  rw [he]
  exact Int.cast_ne_zero.mpr (ne_of_gt hz)

/-- The slope is nonzero for the existing strict positive-root weight order. -/
theorem quadraticSlope_ne_zero_of_weightLE (μ ν : H →ₗ[K] K)
    (hle : BGG.WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) ν μ) (hne : ν ≠ μ) :
    2 * quadraticPolar H (μ-ν) (rho H Δ) ≠ 0 := by
  obtain ⟨c,hc⟩ := hle
  have hex : ∃ i, c i ≠ 0 := by
    by_contra! hz
    have hc0 : c = 0 := Finsupp.ext hz
    rw [hc0,map_zero,sub_eq_zero] at hc
    exact hne hc.symm
  apply quadraticSlope_ne_zero_of_nat_sum H Δ (μ-ν) c hex
  rw [hc]
  simp [BGG.positiveCombination,Finsupp.linearCombination_apply,Finsupp.sum_fintype]

/-- The two quadratic deformations have exactly their constant difference and rho slope;
the common second-order term cancels identically. -/
theorem quadraticValue_deformation_difference (μ ν : H →ₗ[K] K) (t : K) :
    quadraticValue H (μ + (t+1) • rho H Δ) - quadraticValue H (ν + (t+1) • rho H Δ) =
      (quadraticValue H (μ+rho H Δ) - quadraticValue H (ν+rho H Δ)) +
        t * (2 * quadraticPolar H (μ-ν) (rho H Δ)) := by
  simp only [quadraticValue,map_add,map_sub,map_smul,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [quadraticPolar_symm H (rho H Δ) μ,quadraticPolar_symm H (rho H Δ) ν]
  ring

end BGG.Center
