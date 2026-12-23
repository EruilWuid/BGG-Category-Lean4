import BGG.Center.TracePolynomial
import BGG.Center.RootRestriction
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Killing duality and Cartan restrictions of trace invariants. -/
noncomputable section
namespace BGG.Center
open Module MvPolynomial LieAlgebra LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L I J : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasTrivialRadical K L]

/-- The actual nondegenerate Killing form identifies g with its dual. -/
def killingDual : L ≃ₗ[K] Module.Dual K L :=
  (killingForm K L).toDual (killingForm_nondegenerate K L)

theorem killingDual_invariant (x y z : L) :
    killingDual (K:=K) ⁅x,y⁆ z = -killingDual (K:=K) y ⁅x,z⁆ :=
  LieModule.traceForm_lieInvariant K L L x y z

/-- No nondegenerate form needs to be supplied when constructing semisimple trace invariants. -/
def killingTracePolynomial [Fintype J] [DecidableEq J] (b : Basis I K L)
    (ρ : L →ₗ⁅K⁆ Matrix J J K) (d : ℕ) : MvPolynomial I K :=
  tracePolynomial b killingDual ρ d

theorem killingTracePolynomial_invariant [Fintype J] [DecidableEq J] (b : Basis I K L)
    (ρ : L →ₗ⁅K⁆ Matrix J J K) (d : ℕ) (x : L) :
    adjointPolynomial b x (killingTracePolynomial b ρ d) = 0 :=
  tracePolynomial_invariant b killingDual killingDual_invariant ρ d x

variable (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (bH : Basis I K H)

/-- Cartan projection is the orthogonal projection for the Killing form. -/
theorem rootCartanProjection_killing (y : L) (h : H) :
    killingForm K L (rootCartanProjection H bH y : L) h = killingForm K L y h := by
  let f : L →ₗ[K] K := (killingForm K L).flip h
  have he : f.comp (H.toSubmodule.subtype.comp (rootCartanProjection H bH)) = f := by
    apply (fullRootBasis H bH).ext
    intro i
    cases i with
    | inl i =>
      change killingForm K L (rootCartanProjection H bH (fullRootBasis H bH (Sum.inl i)) : L) h =
        killingForm K L (fullRootBasis H bH (Sum.inl i)) h
      rw [fullRootBasis_cartan, rootCartanProjection_cartan]
    | inr α =>
      change killingForm K L (rootCartanProjection H bH (fullRootBasis H bH (Sum.inr α)) : L) h =
        killingForm K L (fullRootBasis H bH (Sum.inr α)) h
      rw [fullRootBasis_root, rootCartanProjection_root]
      change killingForm K L 0 h = killingForm K L (fullRootVector H α) h
      rw [map_zero, LinearMap.zero_apply]
      symm
      apply LieAlgebra.killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H
        (fullRootVector_mem H α) (β := 0)
      · simpa only [rootSpace_zero_eq K L H, LieSubalgebra.mem_toLieSubmodule] using h.property
      · rw [add_zero]
        exact H.isNonZero_coe_root α
  exact LinearMap.congr_fun he y

/-- Restricting a Killing-dual functional is compatible with the Cartan Killing duality. -/
theorem rootCartanProjection_killingDual_symm (f : Module.Dual K L) :
    rootCartanProjection H bH (killingDual.symm f) =
      (cartanEquivDual H).symm (f.comp H.toSubmodule.subtype) := by
  apply (cartanEquivDual H).injective
  ext h
  rw [LinearEquiv.apply_symm_apply]
  change killingForm K L (rootCartanProjection H bH (killingDual.symm f) : L) h = f h
  rw [rootCartanProjection_killing]
  exact LinearMap.BilinForm.apply_toDual_symm_apply f h

variable [Fintype J] [DecidableEq J]

/-- Weight linear forms in the Cartan symmetric algebra, using Killing duality. -/
def weightPolynomial (μ : Module.Dual K H) : MvPolynomial I K :=
  bH.constr K X ((cartanEquivDual H).symm μ)

/-- The Cartan restriction of a trace polynomial is the sum of powers of the weights,
with one term for each vector in a weight basis (hence with their multiplicities). -/
theorem killingTracePolynomial_restriction
    (ρ : L →ₗ⁅K⁆ Matrix J J K) (μ : J → Module.Dual K H)
    (hρ : ∀ h : H, ρ h = Matrix.diagonal (fun j => μ j h)) (d : ℕ) :
    cartanRestriction (killingTracePolynomial (fullRootBasis H bH) ρ d) =
      ∑ j, weightPolynomial H bH (μ j) ^ d := by
  have he (i j : J) : (traceEntryForm ρ i j).comp H.toSubmodule.subtype =
      if i=j then μ i else 0 := by
    ext h
    by_cases hij : i=j <;> simp [traceEntryForm, hρ, Matrix.diagonal_apply, hij]
  have hm : (tracePolynomialMatrix (fullRootBasis H bH) killingDual ρ).map
      (cartanRestriction (K:=K) (C:=I) (N:=H.root)) =
      Matrix.diagonal (fun j => weightPolynomial H bH (μ j)) := by
    apply Matrix.ext
    intro i j
    change cartanRestriction (generatorPolynomial (fullRootBasis H bH)
      (traceMatrixVector killingDual ρ i j)) = _
    rw [cartanRestriction_generator _ bH (rootCartanProjection H bH)
      (fun i => by simp) (fun i => by simp)]
    rw [traceMatrixVector, rootCartanProjection_killingDual_symm, he]
    by_cases h : i=j <;> simp [h, Matrix.diagonal_apply, weightPolynomial]
  change cartanRestriction (Matrix.trace (tracePolynomialMatrix (fullRootBasis H bH) killingDual ρ ^ d)) = _
  rw [AddMonoidHom.map_trace]
  have hp := Matrix.map_pow (tracePolynomialMatrix (fullRootBasis H bH) killingDual ρ) (cartanRestriction (K:=K) (C:=I) (N:=H.root)).toRingHom d
  change (tracePolynomialMatrix (fullRootBasis H bH) killingDual ρ ^ d).map (cartanRestriction (K:=K) (C:=I) (N:=H.root)) = _ at hp
  rw [hp]
  change ((tracePolynomialMatrix (fullRootBasis H bH) killingDual ρ).map (cartanRestriction (K:=K) (C:=I) (N:=H.root)) ^ d).trace = _
  rw [hm, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl
end BGG.Center




