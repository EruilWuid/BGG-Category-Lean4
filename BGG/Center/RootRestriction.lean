import BGG.Center.SymmetricRestriction
import BGG.Center.CartanCoordinates
import BGG.Lie.RootProjection

/-! Chevalley restriction is injective on actual adjoint invariants. -/
noncomputable section
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Restriction to Cartan variables detects every adjoint-invariant polynomial.
This is the injective half of Chevalley restriction, proved using root brackets. -/
theorem rootCartanRestriction_eq_zero
    (p : MvPolynomial (Δ.support ⊕ H.root) K)
    (hp : cartanRestriction p = 0)
    (hinv : ∀ x, adjointPolynomial (fullRootBasis H (cartanBasis H Δ)) x p = 0) : p = 0 := by
  classical
  apply cartanRestriction_injective_on_adjoint_invariants
    (fullRootBasis H (cartanBasis H Δ)) (cartanBasis H Δ)
    (rootCartanProjection H (cartanBasis H Δ))
    (fun i => by simp) (fun i => by simp)
    (fullRootOpposite H) (fun α => -coroot α.val)
    (fun α => neg_ne_zero.mpr (fullRootCoroot_ne_zero H α)) ?_ p hp hinv
  intro α β
  simpa only [fullRootBasis_root] using rootCartanProjection_lie H (cartanBasis H Δ) α β

/-- Equality of Cartan restrictions detects equality of adjoint invariants. -/
theorem rootCartanRestriction_injective
    (p q : MvPolynomial (Δ.support ⊕ H.root) K)
    (hp : ∀ x, adjointPolynomial (fullRootBasis H (cartanBasis H Δ)) x p = 0)
    (hq : ∀ x, adjointPolynomial (fullRootBasis H (cartanBasis H Δ)) x q = 0)
    (he : cartanRestriction p = cartanRestriction q) : p = q := by
  apply sub_eq_zero.mp
  apply rootCartanRestriction_eq_zero H Δ (p-q)
  · simp [he]
  · intro x; simp [hp, hq]
end BGG.Center
