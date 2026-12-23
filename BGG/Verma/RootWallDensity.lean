import BGG.Verma.IntegralRootEmbedding
import BGG.Center.InvariantSeparation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Integer lattice density on actual root hyperplanes. -/
noncomputable section
namespace BGG.Verma

/-- An integer grid detects a polynomial over any characteristic-zero field. -/
theorem polynomial_eq_zero_of_integer_grid {K σ : Type*} [Field K] [CharZero K]
    (p : MvPolynomial σ K)
    (hp : ∀ z : σ → ℤ, MvPolynomial.aeval (fun i => (z i : K)) p = 0) : p = 0 := by
  classical
  apply MvPolynomial.funext_set (fun _ => Set.range (Int.cast : ℤ → K))
    (fun _ => Set.infinite_range_of_injective Int.cast_injective)
  intro x hx
  have hh : ∀ i, ∃ z : ℤ, (z : K) = x i := fun i => hx i (Set.mem_univ i)
  choose z hz using hh
  simpa only [← funext hz, MvPolynomial.aeval_eq_eval, map_zero] using hp z

/-- Integer points on a coordinate hyperplane detect restriction to that hyperplane. -/
theorem polynomial_zero_on_coordinate_wall {K σ : Type*} [Field K] [CharZero K]
    (p : MvPolynomial σ K) (i : σ) (c : ℤ)
    (hp : ∀ z : σ → ℤ, z i = c → MvPolynomial.aeval (fun j => (z j : K)) p = 0)
    (x : σ → K) (hx : x i = (c : K)) : MvPolynomial.aeval x p = 0 := by
  classical
  let q := MvPolynomial.aeval (fun j => if j = i then MvPolynomial.C (c : K)
    else MvPolynomial.X j) p
  have he (y : σ → K) : MvPolynomial.aeval y q =
      MvPolynomial.aeval (Function.update y i (c : K)) p := by
    change ((MvPolynomial.aeval y).comp (MvPolynomial.aeval _)) p = _
    congr 1
    ext j
    by_cases hj : j = i <;> simp [hj, Function.update]
  have hq : q = 0 := by
    apply polynomial_eq_zero_of_integer_grid
    intro z
    rw [he]
    have hu : Function.update (fun j => (z j : K)) i (c : K) =
        fun j => ((Function.update z i c) j : K) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [hu]
    exact hp (Function.update z i c) (by simp)
  have hu : Function.update x i (c : K) = x := Function.update_eq_self_iff.mpr hx.symm
  rw [← hu, ← he, hq, map_zero]

open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Every assignment of simple-coroot coordinates is an actual Cartan weight. -/
def weightOfCoordinates (x : Δ.support → K) : H →ₗ[K] K :=
  (Center.cartanBasis H Δ).constr K x

@[simp] theorem weightCoordinates_weightOfCoordinates (x : Δ.support → K) :
    Center.weightCoordinates H Δ (weightOfCoordinates H Δ x) = x := by
  funext i
  exact (Center.cartanBasis H Δ).constr_basis K x i

/-- Polynomial vanishing on integral points of a simple-coroot wall extends to every weight there. -/
theorem polynomial_zero_on_simple_wall (p : MvPolynomial Δ.support K) (i : Δ.support) (c : ℤ)
    (hp : ∀ lam : H →ₗ[K] K, Center.IntegralWeight H Δ lam →
      lam ((generatorBasis H Δ).h' i) = (c : K) →
      MvPolynomial.aeval (Center.weightCoordinates H Δ lam) p = 0)
    (lam : H →ₗ[K] K) (hlam : lam ((generatorBasis H Δ).h' i) = (c : K)) :
    MvPolynomial.aeval (Center.weightCoordinates H Δ lam) p = 0 := by
  apply polynomial_zero_on_coordinate_wall p i c
  · intro z hz
    let μ := weightOfCoordinates H Δ (fun j => (z j : K))
    have hcoord (j : Δ.support) : μ ((generatorBasis H Δ).h' j) = (z j : K) := by
      simpa only [Center.weightCoordinates,Center.cartanBasis_apply] using
        congrFun (weightCoordinates_weightOfCoordinates H Δ (fun j => (z j : K))) j
    have hm : Center.IntegralWeight H Δ μ := fun j => ⟨z j,hcoord j⟩
    simpa only [μ,weightCoordinates_weightOfCoordinates] using hp μ hm (by rw [hcoord,hz])
  · simpa only [Center.weightCoordinates,Center.cartanBasis_apply] using hlam

/-- Every actual root is a Weyl translate of a simple root. -/
theorem exists_weyl_simple_root (a : H.root) :
    ∃ (w : Center.simpleReflectionGroup H Δ) (i : Δ.support),
      w.val.indexEquiv i = a := by
  apply Δ.induction_reflect a
  · intro b hb
    obtain ⟨w,i,hi⟩ := hb
    exact ⟨rootReflectionGroup H Δ b * w,i,by simpa [rootReflectionGroup] using (congrArg ((rootSystem H).reflectionPerm b) hi)⟩
  · intro b hb
    exact ⟨1,⟨b,hb⟩,rfl⟩
  · intro b j hb hj
    obtain ⟨w,i,hi⟩ := hb
    exact ⟨rootReflectionGroup H Δ j * w,i,by simpa [rootReflectionGroup] using (congrArg ((rootSystem H).reflectionPerm j) hi)⟩

/-- Shifted coroot values are transported by the actual root-index action. -/
theorem shifted_coroot_dotAction (g : (rootSystem H).Aut) (lam : H →ₗ[K] K) (a : H.root) :
    (Center.dotAction H Δ g lam + Center.rho H Δ)
      ((rootSystem H).coroot (g.indexEquiv a)) =
      (lam + Center.rho H Δ) ((rootSystem H).coroot a) := by
  change (g.weightEquiv (lam + Center.rho H Δ) - Center.rho H Δ + Center.rho H Δ) _ = _
  rw [sub_add_cancel]
  have ht := g.toLinearMap_weightEquiv (lam + Center.rho H Δ)
    ((rootSystem H).coroot (g.indexEquiv a))
  simp only [rootSystem_toLinearMap_apply] at ht
  rw [ht]
  have hc := RootPairing.Hom.coroot_coweightMap_apply (rootSystem H) (rootSystem H) (g.indexEquiv a) g.toHom
  simpa using congrArg (lam + Center.rho H Δ) hc

/-- Integral weights are polynomially dense in every integral shifted root hyperplane. -/
theorem polynomial_zero_on_root_wall (p : MvPolynomial Δ.support K) (a : H.root) (n : ℤ)
    (hp : ∀ lam : H →ₗ[K] K, Center.IntegralWeight H Δ lam →
      (lam + Center.rho H Δ) ((rootSystem H).coroot a) = (n : K) →
      MvPolynomial.aeval (Center.weightCoordinates H Δ lam) p = 0)
    (lam : H →ₗ[K] K)
    (hlam : (lam + Center.rho H Δ) ((rootSystem H).coroot a) = (n : K)) :
    MvPolynomial.aeval (Center.weightCoordinates H Δ lam) p = 0 := by
  obtain ⟨w,i,hi⟩ := exists_weyl_simple_root H Δ a
  let μ := Center.dotAction H Δ w⁻¹ lam
  have hback : Center.dotAction H Δ w μ = lam := by
    simp only [μ, ← Center.dotAction_mul, mul_inv_cancel,
      Center.dotAction_one]
  have hc : (rootSystem H).coroot i = (generatorBasis H Δ).h' i :=
    (Subtype.ext (generatorBasis_h H Δ i)).symm
  have hμ : μ ((generatorBasis H Δ).h' i) = ((n-1 : ℤ) : K) := by
    have he := shifted_coroot_dotAction H Δ w μ i
    rw [hi,hback,hlam,hc,LinearMap.add_apply,Center.rho_coroot] at he
    push_cast
    linear_combination -he
  have hq : MvPolynomial.aeval (Center.weightCoordinates H Δ μ)
      (Center.dotPolynomialPull H Δ w p) = 0 := by
    apply polynomial_zero_on_simple_wall H Δ _ i (n-1) _ μ hμ
    intro η hη hwall
    rw [Center.eval_dotPolynomialPull]
    apply hp _ (CategoryO.integralWeight_dotAction H Δ w η hη)
    rw [← hi,shifted_coroot_dotAction,hc,LinearMap.add_apply,Center.rho_coroot,hwall]
    push_cast
    ring
  rwa [Center.eval_dotPolynomialPull,hback] at hq

/-- Nonzero kernels of a polynomial matrix persist from integral points to the whole root wall. -/
theorem polynomial_matrix_kernel_on_root_wall {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J (MvPolynomial Δ.support K)) (a : H.root) (n : ℤ)
    (hA : ∀ μ : H →ₗ[K] K, Center.IntegralWeight H Δ μ →
      (μ + Center.rho H Δ) ((rootSystem H).coroot a) = (n : K) →
      ∃ v : J → K, v ≠ 0 ∧ (A.map (MvPolynomial.aeval (Center.weightCoordinates H Δ μ))).mulVec v = 0)
    (lam : H →ₗ[K] K)
    (hlam : (lam + Center.rho H Δ) ((rootSystem H).coroot a) = (n : K)) :
    ∃ v : J → K, v ≠ 0 ∧
      (A.map (MvPolynomial.aeval (Center.weightCoordinates H Δ lam))).mulVec v = 0 := by
  classical
  let F := (A.map (MvPolynomial.aeval (Center.weightCoordinates H Δ lam))).mulVecLin
  by_contra! hnone
  have hker : F.ker = ⊥ := LinearMap.ker_eq_bot'.mpr (fun v hv => by
    by_contra hv0
    exact hnone v hv0 hv)
  obtain ⟨g,hg⟩ := F.exists_leftInverse_of_injective hker
  let B := LinearMap.toMatrix' g
  have hBA : B * A.map (MvPolynomial.aeval (Center.weightCoordinates H Δ lam)) = 1 := by
    have he := congrArg LinearMap.toMatrix' hg
    simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id,
      F, ← Matrix.toLin'_apply',LinearMap.toMatrix'_toLin'] using he
  let q : MvPolynomial Δ.support K := ((B.map MvPolynomial.C) * A).det
  have heval (μ : H →ₗ[K] K) :
      MvPolynomial.aeval (Center.weightCoordinates H Δ μ) q =
      (B * A.map (MvPolynomial.aeval (Center.weightCoordinates H Δ μ))).det := by
    dsimp only [q]
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp [Matrix.mul_apply,Matrix.map_apply]
  have hzero : MvPolynomial.aeval (Center.weightCoordinates H Δ lam) q = 0 := by
    apply polynomial_zero_on_root_wall H Δ q a n _ lam hlam
    intro μ hμ hw
    obtain ⟨v,hv,hAv⟩ := hA μ hμ hw
    rw [heval]
    by_contra hd
    apply hv
    apply Matrix.mulVec_injective_of_det_ne_zero hd
    rw [← Matrix.mulVec_mulVec,hAv,Matrix.mulVec_zero,Matrix.mulVec_zero]
  rw [heval,hBA,Matrix.det_one] at hzero
  exact one_ne_zero hzero

end BGG.Verma






