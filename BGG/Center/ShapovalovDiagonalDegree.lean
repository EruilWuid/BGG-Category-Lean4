import BGG.Center.ShapovalovStrictDegree
import BGG.Center.ShapovalovDeterminantFormula

/-! Exactly the diagonal attains twice the degree equal to the sum of the lengths.
We use the determinant formula only for the converse direction. -/
set_option Elab.async false
noncomputable section
namespace BGG.Center
open BGG.PBW BGG.Center.RootProduct
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

theorem permutation_degree_drop {k σ J : Type*} [Field k] [Fintype J]
    (A : Matrix J J (MvPolynomial σ k)) (d : J → ℕ)
    (hb : ∀ i j, 2*(A i j).totalDegree ≤ d i + d j)
    (p : Equiv.Perm J) (hp : ∃ i, 2*(A (p i) i).totalDegree < d (p i) + d i) :
    (∏ i, A (p i) i).totalDegree < ∑ i, d i := by
  have he : ∑ i, 2*(A (p i) i).totalDegree < ∑ i, (d (p i) + d i) := by
    obtain ⟨i,hi⟩ := hp
    exact Finset.sum_lt_sum (fun j _ => hb (p j) j) ⟨i,Finset.mem_univ _,hi⟩
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Equiv.sum_comp p d] at he
  apply lt_of_le_of_lt (MvPolynomial.totalDegree_finsetProd _ _)
  omega

theorem diagonal_degree_of_full_det {k σ J : Type*} [Field k] [Fintype J] [DecidableEq J]
    (A : Matrix J J (MvPolynomial σ k)) (d : J → ℕ)
    (hb : ∀ i j, 2*(A i j).totalDegree ≤ d i + d j)
    (hs : ∀ i j, i ≠ j → 2*(A i j).totalDegree < d i + d j)
    (hd : A.det.totalDegree = ∑ j, d j) (i : J) :
    (A i i).totalDegree = d i := by
  by_contra hne
  have hi := hb i i
  have hp (p : Equiv.Perm J) : (∏ j, A (p j) j).totalDegree < ∑ j, d j := by
    apply permutation_degree_drop A d hb p
    refine ⟨i,?_⟩
    by_cases hpi : p i = i
    · rw [hpi]; omega
    · exact hs _ _ hpi
  let n := (∑ j, d j) - 1
  have hm : A.det ∈ polynomialDegreeLE σ n := by
    rw [Matrix.det_apply]
    apply Submodule.sum_mem
    intro p _
    have hm' : (∏ j, A (p j) j) ∈ polynomialDegreeLE σ n := Nat.le_sub_one_of_lt (hp p)
    exact (polynomialDegreeLE (K:=k) σ n).toAddSubgroup.zsmul_mem hm' (p.sign : ℤ)
  change A.det.totalDegree ≤ n at hm
  have hpos := hp (Equiv.refl J)
  unfold n at hm
  omega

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

theorem shapovalov_diagonal_degree (u : W) :
    ((C₀) u.val u.val).totalDegree = u.val.length := by
  let ν := negativeWordWeight H Δ u.val
  let A := (Verma.shapovalovMatrix H Δ ν).map (cartanPolynomial H Δ)
  let d := fun i : Verma.WeightWords H Δ ν => i.val.val.length
  have hd : A.det.totalDegree = ∑ i, d i := by
    have he := shapovalovDeterminant_totalDegree_eq H Δ ν
    rw [shapovalovDeterminant_polynomial] at he
    exact he
  refine diagonal_degree_of_full_det A d ?_ ?_ hd ⟨u,rfl⟩
  · intro i j
    change 2 * ((C₀) i.val.val j.val.val).totalDegree ≤ i.val.val.length + j.val.val.length
    have hb := shapovalov_coefficient_totalDegree H Δ i.val.val j.val.val
    rw [two_mul]
    exact Nat.add_le_add (le_min_iff.mp hb).1 (le_min_iff.mp hb).2
  · intro i j hij
    exact shapovalov_strict_off_diagonal H Δ i.val j.val (fun he => hij (Subtype.ext he))

theorem shapovalov_twice_degree_eq_iff (u v : W) :
    2 * ((C₀) u.val v.val).totalDegree = u.val.length + v.val.length ↔ u = v := by
  constructor
  · intro h
    by_contra hne
    exact (shapovalov_strict_off_diagonal H Δ u v hne).ne h
  · rintro rfl
    rw [shapovalov_diagonal_degree,two_mul]

end BGG.Center
