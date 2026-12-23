import BGG.Verma.WeakBGGCoverNonzero
import Mathlib.Basic.Real.Basic

/-! Exercise §6.7 for the edge coefficients of the actual BGG complex.
Reality is required only of the four edge coefficients of the specified square. -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma.WeakBGGSquareSigns
open BGG.Weight BGG.Verma.WeakBGGCoverNonzero LieAlgebra.IsKilling
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def likeSigns (a b : ℝ) : Prop := (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)
def oppositeSigns (a b : ℝ) : Prop := (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)

theorem signs_of_two_paths (a b c d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (he : a*b + c*d = 0) :
    (likeSigns a b ∧ oppositeSigns c d) ∨ (oppositeSigns a b ∧ likeSigns c d) := by
  have hd : c*d = -(a*b) := eq_neg_of_add_eq_zero_right he
  rcases lt_or_gt_of_ne (mul_ne_zero ha hb) with hn | hp
  · exact Or.inr ⟨mul_neg_iff.mp hn,mul_pos_iff.mp (hd.symm ▸ neg_pos.mpr hn)⟩
  · exact Or.inl ⟨mul_pos_iff.mp hp,mul_neg_iff.mp (hd.symm ▸ neg_lt_zero.mpr hp)⟩

universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
local notation "ℓ" => weylLength H Δ
local notation "e" => entry H Δ lam hlam

theorem edge_nonzero {u v : (rootSystem H).weylGroup}
    (huv : WeylBruhatLE H Δ u v) (hl : ℓ v = ℓ u + 1) : e u v ≠ 0 :=
  nonzero_all_covers H Δ (e) (row_support H Δ lam hlam)
    (fun x y h g _ => square_relation H Δ lam hlam x y h g) huv hl

theorem square_sum {u v : (rootSystem H).weylGroup}
    (huv : WeylBruhatLE H Δ u v) (hl : ℓ v = ℓ u + 2)
    (x y : Mid H Δ u v) (hxy : x ≠ y) :
    e u x * e x v + e u y * e y v = 0 := by
  have hc := rank_two_thin H Δ huv hl
  let : Finite (Mid H Δ u v) := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  let := Fintype.ofFinite (Mid H Δ u v)
  rw [Nat.card_eq_fintype_card] at hc
  have hs : ({x,y} : Finset (Mid H Δ u v)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hxy,hc]
  have he := square_relation H Δ lam hlam u v huv hl
  rw [← hs,Finset.sum_insert (by simp [hxy]),Finset.sum_singleton] at he
  exact he

theorem real_edge_signs {u v : (rootSystem H).weylGroup}
    (huv : WeylBruhatLE H Δ u v) (hl : ℓ v = ℓ u + 2)
    (x y : Mid H Δ u v) (hxy : x ≠ y) (φ : ℝ →+* K)
    (a b c d : ℝ) (ha : φ a = e u x) (hb : φ b = e x v)
    (hc : φ c = e u y) (hd : φ d = e y v) :
    (likeSigns a b ∧ oppositeSigns c d) ∨ (oppositeSigns a b ∧ likeSigns c d) := by
  have hux := edge_nonzero H Δ lam hlam x.property.1 x.property.2.2
  have hxv := edge_nonzero H Δ lam hlam x.property.2.1 (by rw [x.property.2.2]; omega)
  apply signs_of_two_paths
  · intro hz
    exact hux (by rw [← ha,hz,map_zero])
  · intro hz
    exact hxv (by rw [← hb,hz,map_zero])
  · apply φ.injective
    rw [map_add,map_mul,map_mul,map_zero,ha,hb,hc,hd]
    exact square_sum H Δ lam hlam huv hl x y hxy

end BGG.Verma.WeakBGGSquareSigns
