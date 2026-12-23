import BGG.Lie.RootBasis
import Mathlib.Algebra.Lie.Quotient

/-!
# The actual Borel quotient and its negative-root basis

The quotient has the natural Borel action.  The negative-root complement is
identified with it as a vector space; no Borel equivariance of that complement
is asserted.  The displayed weight formula is for the Cartan inclusion.
-/
noncomputable section
namespace BGG.Lie.BorelQuotient
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The genuine quotient module for the adjoint action of the upper Borel. -/
abbrev Space := L ⧸ (bPos H Δ).toLieSubmodule

/-- Its underlying linear quotient map. -/
def quotientMap : L →ₗ[K] Space H Δ := (bPos H Δ).toSubmodule.mkQ

/-- The quotient map intertwines the actual Borel actions. -/
theorem quotientMap_lie (x : bPos H Δ) (z : L) :
    quotientMap H Δ ⁅(x : L), z⁆ = ⁅x, quotientMap H Δ z⁆ := rfl

/-- Borel vectors vanish in the actual quotient. -/
theorem quotientMap_borel (x : bPos H Δ) : quotientMap H Δ (x : L) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr x.property

/-- Projection to the negative-root vector-space complement. -/
def negativeProjection : L →ₗ[K] nNeg H Δ :=
  (LinearMap.fst K (nNeg H Δ) (bPos H Δ)).comp (negativeBorelEquiv H Δ).symm.toLinearMap

/-- On the triangular decomposition, the projection selects the negative component. -/
theorem negativeProjection_add (x : nNeg H Δ) (y : bPos H Δ) :
    negativeProjection H Δ ((x : L) + (y : L)) = x := by
  change ((negativeBorelEquiv H Δ).symm ((x : L) + (y : L))).1 = x
  rw [← negativeBorelEquiv_apply H Δ (x, y), LinearEquiv.symm_apply_apply]

/-- The negative projection vanishes on the Borel subspace. -/
theorem negativeProjection_borel (y : bPos H Δ) :
    negativeProjection H Δ (y : L) = 0 := by
  simpa only [ZeroMemClass.coe_zero, zero_add] using negativeProjection_add H Δ 0 y

/-- The negative projection descends to the actual quotient. -/
def fromQuotient : Space H Δ →ₗ[K] nNeg H Δ :=
  (bPos H Δ).toSubmodule.liftQ (negativeProjection H Δ)
    (by intro x hx; exact negativeProjection_borel H Δ ⟨x, hx⟩)

/-- Evaluation of the descended projection on a quotient representative. -/
theorem fromQuotient_mk (x : L) :
    fromQuotient H Δ (quotientMap H Δ x) = negativeProjection H Δ x := rfl

/-- The negative-root complement identifies linearly with the actual Borel quotient. -/
def negativeEquiv : nNeg H Δ ≃ₗ[K] Space H Δ where
  toFun x := quotientMap H Δ (x : L)
  invFun := fromQuotient H Δ
  left_inv x := by
    rw [fromQuotient_mk]
    simpa only [ZeroMemClass.coe_zero, add_zero] using negativeProjection_add H Δ x 0
  right_inv z := by
    induction z using Submodule.Quotient.induction_on with
    | H x =>
      change quotientMap H Δ (negativeProjection H Δ x : L) = quotientMap H Δ x
      obtain ⟨p, rfl⟩ := (negativeBorelEquiv H Δ).surjective x
      rw [negativeBorelEquiv_apply, negativeProjection_add, map_add,
        quotientMap_borel, add_zero]
  map_add' x y := (quotientMap H Δ).map_add x y
  map_smul' c x := (quotientMap H Δ).map_smul c x

/-- The forward equivalence is precisely the original quotient map. -/
theorem negativeEquiv_apply (x : nNeg H Δ) :
    negativeEquiv H Δ x = quotientMap H Δ (x : L) := rfl

/-- A basis of the actual quotient indexed by the actual negative roots. -/
def quotientBasis : Module.Basis (NegativeRoot H Δ) K (Space H Δ) :=
  (rootBasis H Δ).map (negativeEquiv H Δ)

/-- The Cartan subalgebra is contained in the chosen upper Borel. -/
theorem cartan_le_borel : H ≤ bPos H Δ := by
  intro x hx
  change x ∈ H.toSubmodule ⊔ (nPos H Δ).toSubmodule
  exact Submodule.mem_sup_left hx

/-- The actual Cartan-to-Borel Lie algebra homomorphism. -/
def cartanInclusion : H →ₗ⁅K⁆ bPos H Δ :=
  LieSubalgebra.inclusion (cartan_le_borel H Δ)

/-- The Cartan weights of the quotient basis are the original negative roots. -/
theorem lie_quotientBasis (h : H) (i : NegativeRoot H Δ) :
    ⁅cartanInclusion H Δ h, quotientBasis H Δ i⁆ =
      negativeWeight H Δ i h • quotientBasis H Δ i := by
  change ⁅cartanInclusion H Δ h, quotientMap H Δ (rootBasis H Δ i : L)⁆ =
    negativeWeight H Δ i h • quotientMap H Δ (rootBasis H Δ i : L)
  rw [← quotientMap_lie]
  change quotientMap H Δ ⁅(h : L), (rootBasis H Δ i : L)⁆ = _
  rw [lie_rootBasis, map_smul]

end BGG.Lie.BorelQuotient
