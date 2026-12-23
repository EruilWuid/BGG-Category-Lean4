import BGG.Center.RootChargeBound
import BGG.Center.RootChargePBW
import Mathlib.Data.List.Sort

/-! A sharp strict inequality for off-diagonal Shapovalov coefficients.
Twice the degree is strictly below the sum of the lengths. This implies
strictness in the minimum bound for equal lengths. -/
set_option Elab.async false
noncomputable section
namespace BGG.Center
open BGG.PBW BGG.Center.RootProduct
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
local notation "N" => finrank K (nNeg H Δ)
local notation "W" => OrderedWord (N)
local notation "I" => Fin (N)
local notation "C₀" => fun (u v : List (I)) =>
  cartanPolynomial H Δ
    (Shapovalov.universalPairing H Δ (negativeWord H Δ u) (negativeWord H Δ v))


theorem shapovalov_strict_of_not_perm (u v : List (I)) (hne : ¬ u.Perm v) :
    2 * ((C₀) u v).totalDegree < u.length + v.length := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt List.perm_iff_count.mpr hne)
  have hp : 0 < u.length + v.length := by
    by_contra! he
    have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
    have hv : v = [] := List.length_eq_zero_iff.mp (by omega)
    exact hi (by rw [hu,hv])
  let d := (u.length + v.length - 1) / 2
  have hb : ((C₀) u v).totalDegree ≤ d := by
    apply cartanPolynomial_totalDegree_le H Δ (cartanBasis H Δ) d
    rw [← pairingWord_projection]
    apply projection_bound Δ (signedCount Δ i) (signedCount_neg Δ i)
    · rw [pairingWord_length]
      unfold d; omega
    · intro _
      rw [pairingWord_charge]
      omega
  unfold d at hb
  omega

theorem shapovalov_strict_off_diagonal (u v : W) (hne : u ≠ v) :
    2 * ((C₀) u.val v.val).totalDegree < u.val.length + v.val.length := by
  apply shapovalov_strict_of_not_perm
  intro hp
  exact hne (Subtype.ext (List.Perm.eq_of_sortedLE u.property v.property hp))

theorem shapovalov_strict_min_of_length_eq (u v : W) (hne : u ≠ v)
    (hl : u.val.length = v.val.length) :
    ((C₀) u.val v.val).totalDegree < min u.val.length v.val.length := by
  have he := shapovalov_strict_off_diagonal H Δ u v hne
  omega

end BGG.Center
