import BGG.Lie.Triangular
import Mathlib.Algebra.Lie.OfAssociative

/-! Extending a Cartan weight to the upper Borel character. -/
noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
namespace BGG.Lie.Triangular
open LieAlgebra LieSubalgebra Module
variable {ι R L : Type*} [Fintype ι] [CommRing R] [LieRing L] [LieAlgebra R L]
  {H : LieSubalgebra R L} (b : LieAlgebra.Basis ι H)
  [IsDomain R] [CharZero R] [IsTorsionFree R L]

/-- Projection from the upper Borel to its Cartan component. -/
def cartanProjection : bPos b →ₗ[R] H :=
  (LinearMap.fst R H (nPos b)).comp (borelEquiv b).symm.toLinearMap

@[simp] theorem cartanProjection_borelEquiv (h : H) (u : nPos b) :
    cartanProjection b (borelEquiv b (h, u)) = h := by
  simp [cartanProjection]

theorem cartanProjection_eq_zero {x : bPos b} (hx : (x : L) ∈ nPos b) :
    cartanProjection b x = 0 := by
  have he : x = borelEquiv b (0, ⟨x, hx⟩) := by
    apply Subtype.ext
    simp
  rw [he, cartanProjection_borelEquiv]

omit [IsDomain R] [CharZero R] [IsTorsionFree R L] in
theorem borel_lie_mem_nPos (x y : bPos b) : ⁅(x : L), (y : L)⁆ ∈ nPos b := by
  obtain ⟨h, hh, u, hu, he⟩ := Submodule.mem_sup.mp x.property
  obtain ⟨k, hk, v, hv, hf⟩ := Submodule.mem_sup.mp y.property
  rw [← he, ← hf, lie_add, add_lie, add_lie]
  have hhk : ⁅h, k⁆ = 0 := by
    let := b.isLieAbelian_cartan
    have hz : ⁅(⟨h, hh⟩ : H), (⟨k, hk⟩ : H)⁆ = 0 := trivial_lie_zero H H _ _
    exact congrArg Subtype.val hz
  rw [hhk, zero_add]
  apply add_mem
  · rw [← lie_skew, neg_mem_iff]
    exact cartan_lie_nPos b hk hu
  · exact add_mem (cartan_lie_nPos b hh hv) ((nPos b).lie_mem hu hv)

/-- Every weight on the Cartan extends to a Borel character vanishing on positive roots. -/
def borelCharacter (μ : H →ₗ[R] R) : bPos b →ₗ⁅R⁆ R where
  __ := μ.comp (cartanProjection b)
  map_lie' {x y} := by
    change μ (cartanProjection b ⁅x, y⁆) = ⁅μ (cartanProjection b x), μ (cartanProjection b y)⁆
    rw [cartanProjection_eq_zero b (borel_lie_mem_nPos b x y), map_zero]
    simp [Ring.lie_def, mul_comm]

@[simp] theorem borelCharacter_borelEquiv (μ : H →ₗ[R] R) (h : H) (u : nPos b) :
    borelCharacter b μ (borelEquiv b (h, u)) = μ h := by
  change μ (cartanProjection b (borelEquiv b (h, u))) = μ h
  rw [cartanProjection_borelEquiv]

theorem borelCharacter_eq_zero (μ : H →ₗ[R] R) {x : bPos b} (hx : (x : L) ∈ nPos b) :
    borelCharacter b μ x = 0 := by
  change μ (cartanProjection b x) = 0
  rw [cartanProjection_eq_zero b hx, map_zero]

/-- The inclusion of the Cartan in its upper Borel. -/
def cartanToBorel : H →ₗ⁅R⁆ bPos b :=
  LieSubalgebra.inclusion (fun _ hx => Submodule.mem_sup_left hx)

/-- The inclusion of positive roots in their upper Borel. -/
def positiveToBorel : nPos b →ₗ⁅R⁆ bPos b :=
  LieSubalgebra.inclusion (fun _ hx => Submodule.mem_sup_right hx)

@[simp] theorem borelCharacter_cartan (μ : H →ₗ[R] R) (h : H) :
    borelCharacter b μ (cartanToBorel b h) = μ h := by
  have he : cartanToBorel b h = borelEquiv b (h, 0) := by
    apply Subtype.ext
    simp [cartanToBorel]
    rfl
  rw [he, borelCharacter_borelEquiv]

@[simp] theorem borelCharacter_positive (μ : H →ₗ[R] R) (u : nPos b) :
    borelCharacter b μ (positiveToBorel b u) = 0 :=
  borelCharacter_eq_zero b μ u.property

end BGG.Lie.Triangular


