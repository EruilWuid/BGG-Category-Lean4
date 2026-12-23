import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Determinant vanishing order from the actual kernel dimension of the constant matrix. -/
noncomputable section
namespace BGG.Center
open Matrix Polynomial Module

/-- Divisibility in a fixed set of columns contributes that many factors to the determinant. -/
theorem pow_card_dvd_det_of_columns {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (A : Matrix I I R) (q : R) (s : Finset I)
    (hs : ∀ j ∈ s, ∀ i, q ∣ A i j) : q ^ s.card ∣ A.det := by
  classical
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have hp : q ^ s.card ∣ ∏ j ∈ s, A (σ j) j := by
    simpa using Finset.prod_dvd_prod_of_dvd (fun _ : I => q) (fun j => A (σ j) j)
      (fun j hj => hs j hj (σ j))
  exact hp.trans (Finset.prod_dvd_prod_of_subset s Finset.univ _ (Finset.subset_univ s))

/-- A polynomial matrix determinant vanishes at least to the constant matrix's corank. -/
theorem X_pow_corank_dvd_det {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K[X]) :
    X ^ (Fintype.card I - (A.map (Polynomial.eval 0)).rank) ∣ A.det := by
  classical
  let A₀ := A.map (Polynomial.eval 0)
  obtain ⟨V,U,e,hV,hU,hform⟩ := Matrix.exists_rank_normal_form A₀
  let B : Matrix I I K[X] := (V.map Polynomial.C) * A * (U.map Polynomial.C)
  have hB : B.map (Polynomial.eval 0) = V * A₀ * U := by
    ext i j
    simp [B,A₀,Matrix.mul_apply,Matrix.map_apply,Polynomial.eval_finsetSum,Polynomial.eval_mul]
  let s : Finset I := Finset.univ.filter (fun i => (e i).isRight)
  have hs : s.card = Fintype.card I - A₀.rank := by
    change (Finset.univ.filter (fun i => (e i).isRight)).card = _
    rw [Finset.card_filter]
    have he := Fintype.sum_equiv e (fun i => if (e i).isRight then 1 else 0)
      (fun j => if j.isRight then 1 else 0) (fun _ => rfl)
    simpa only [Fintype.sum_sum_type,Sum.isRight_inl,Sum.isRight_inr,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,zero_add,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using he
  have hcols : ∀ j ∈ s, ∀ i, (X : K[X]) ∣ B i j := by
    intro j hj i
    rw [Polynomial.X_dvd_iff]
    have hj' : (e j).isRight := (Finset.mem_filter.mp hj).2
    have he := congrArg (fun M : Matrix I I K => M i j) (hB.trans hform)
    cases hji : e j with
    | inl t => simp [hji] at hj'
    | inr t =>
      cases hii : e i <;> simpa [Matrix.map_apply,Matrix.submatrix_apply,hji,hii,Polynomial.coeff_zero_eq_eval_zero] using he
  have hd : (X : K[X]) ^ (Fintype.card I - A₀.rank) ∣ B.det := by
    rw [← hs]
    exact pow_card_dvd_det_of_columns B X s hcols
  have hu : IsUnit (U.map Polynomial.C).det := by
    change IsUnit (Polynomial.C.mapMatrix _).det
    rw [← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det U).mp hU).map Polynomial.C
  have hv : IsUnit (V.map Polynomial.C).det := by
    change IsUnit (Polynomial.C.mapMatrix _).det
    rw [← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det V).mp hV).map Polynomial.C
  change (X : K[X]) ^ (Fintype.card I - A₀.rank) ∣ A.det
  dsimp only [B] at hd
  rw [Matrix.det_mul,Matrix.det_mul] at hd
  exact hv.dvd_mul_left.mp (hu.dvd_mul_right.mp hd)

/-- Any lower bound on the actual constant-term kernel gives the same determinant divisibility order. -/
theorem X_pow_dvd_det_of_le_kernel {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K[X]) (k : ℕ)
    (hk : k ≤ finrank K (A.map (Polynomial.eval 0)).mulVecLin.ker) :
    (X : K[X]) ^ k ∣ A.det := by
  have hn := (A.map (Polynomial.eval 0)).mulVecLin.finrank_range_add_finrank_ker
  have he : finrank K (A.map (Polynomial.eval 0)).mulVecLin.ker =
      Fintype.card I - (A.map (Polynomial.eval 0)).rank := by
    rw [Module.finrank_pi] at hn
    change (A.map (Polynomial.eval 0)).rank + _ = _ at hn
    omega
  rw [he] at hk
  exact (pow_dvd_pow X hk).trans (X_pow_corank_dvd_det A)

end BGG.Center


