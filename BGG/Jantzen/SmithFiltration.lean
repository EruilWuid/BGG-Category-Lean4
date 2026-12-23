import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Module.Submodule.Pointwise

/-! The actual reduction of divisibility lattices over a DVR, computed in Smith coordinates. -/
noncomputable section
namespace BGG.Jantzen
open IsLocalRing IsDiscreteValuationRing Module
variable {R ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Fintype ι]

local instance residue_surj : RingHomSurjective (residue R) := ⟨residue_surjective⟩

/-- Coordinatewise reduction to the actual residue field. -/
def reduction : (ι → R) →ₛₗ[residue R] (ι → ResidueField R) where
  toFun x j := residue R (x j)
  map_add' x y := by ext j; exact map_add _ _ _
  map_smul' c x := by ext j; exact map_mul _ _ _

/-- The lattice defined by divisibility of each diagonal coordinate. -/
def diagonalLattice (π : R) (d : ι → R) (i : ℕ) : Submodule R (ι → R) where
  carrier := {x | ∀ j, π ^ i ∣ d j * x j}
  zero_mem' := by simp
  add_mem' hx hy j := by simpa [mul_add] using dvd_add (hx j) (hy j)
  smul_mem' c x hx j := by
    simpa [Pi.smul_apply, smul_eq_mul, mul_left_comm] using dvd_mul_of_dvd_right (hx j) c

/-- The image of the divisibility lattice under reduction, not a stipulated filtration. -/
def diagonalFiltration (π : R) (d : ι → R) (i : ℕ) :
    Submodule (ResidueField R) (ι → ResidueField R) :=
  (diagonalLattice π d i).map reduction

/-- The reduced image is exactly the coordinate subspace where the diagonal is divisible. -/
theorem diagonalFiltration_eq (π : R) (d : ι → R) (i : ℕ) :
    diagonalFiltration π d i =
      Pi.spanSubset (ResidueField R) {j | π ^ i ∣ d j} := by
  classical
  ext v
  rw [diagonalFiltration, Submodule.mem_map, Pi.mem_spanSubset_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ j hj
    change residue R (x j) = 0
    by_contra hn
    have hu : IsUnit (x j) := (residue_ne_zero_iff_isUnit _).mp hn
    obtain ⟨u, hu⟩ := hu
    have hd := hx j
    rw [← hu] at hd
    apply hj
    obtain ⟨c, hc⟩ := hd
    refine ⟨c * ↑(u⁻¹), ?_⟩
    calc
      d j = (d j * ↑u) * ↑(u⁻¹) := by simp [mul_assoc]
      _ = π ^ i * (c * ↑(u⁻¹)) := by rw [hc]; simp [mul_assoc]
  · intro hv
    choose x hx using fun j => residue_surjective (v j)
    refine ⟨fun j => if π ^ i ∣ d j then x j else 0, ?_, ?_⟩
    · intro j
      dsimp only
      split_ifs with h
      · exact dvd_mul_of_dvd_left h _
      · simp
    · ext j
      by_cases h : π ^ i ∣ d j
      · simp [reduction, h, hx]
      · simpa [reduction, h] using (hv j h).symm

/-- The residue-field dimension counts the surviving diagonal coordinates. -/
theorem finrank_diagonalFiltration (π : R) (d : ι → R) (i : ℕ) :
    finrank (ResidueField R) (diagonalFiltration π d i) =
      ({j | π ^ i ∣ d j} : Set ι).ncard := by
  rw [diagonalFiltration_eq, Pi.dim_spanSubset]

/-- For uniformizer powers, coordinate survival is the inequality on exponents. -/
theorem finrank_powerFiltration (π : R) (hπ : Irreducible π) (a : ι → ℕ) (i : ℕ) :
    finrank (ResidueField R) (diagonalFiltration π (fun j => π ^ a j) i) =
      ({j | i ≤ a j} : Set ι).ncard := by
  rw [finrank_diagonalFiltration]
  congr 1
  ext j
  exact pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit

/-- Double counting the surviving coordinates gives the sum of Smith exponents. -/
theorem sum_finrank_powerFiltration (π : R) (hπ : Irreducible π) (a : ι → ℕ)
    (N : ℕ) (hN : ∀ j, a j ≤ N) :
    ∑ i ∈ Finset.range N,
      finrank (ResidueField R) (diagonalFiltration π (fun j => π ^ a j) (i + 1)) =
        ∑ j, a j := by
  classical
  simp_rw [finrank_powerFiltration π hπ]
  have hcard (i : ℕ) : ({j | i + 1 ≤ a j} : Set ι).ncard =
      ∑ j, if i + 1 ≤ a j then 1 else 0 := by
    simp [Set.ncard_eq_toFinset_card', Finset.sum_boole]
  simp_rw [hcard]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_boole]
  have hf : (Finset.range N).filter (fun i => i + 1 ≤ a j) = Finset.range (a j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have := hN j
    omega
  rw [hf, Finset.card_range]
  rfl

section Intrinsic
open scoped TensorProduct Pointwise
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The intrinsic divisibility lattice for a linear map. -/
def lattice (f : M →ₗ[R] N) (π : R) (i : ℕ) : Submodule R M :=
  (π ^ i • (⊤ : Submodule R N)).comap f

/-- The canonical reduction into the scalar extension to the residue field. -/
def reduce : M →ₛₗ[residue R] (ResidueField R ⊗[R] M) where
  toFun x := 1 ⊗ₜ[R] x
  map_add' x y := TensorProduct.tmul_add _ _ _
  map_smul' c x := by
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
    congr 1


/-- Jantzen's reduced layer is the actual image of the divisibility lattice. -/
def filtration (f : M →ₗ[R] N) (π : R) (i : ℕ) :
    Submodule (ResidueField R) (ResidueField R ⊗[R] M) :=
  (lattice f π i).map reduce

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- Scalar divisibility in a free module is coordinatewise divisibility. -/
theorem mem_smul_top_iff (b : Basis ι R M) (r : R) (x : M) :
    x ∈ r • (⊤ : Submodule R M) ↔ ∀ j, r ∣ b.repr x j := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    exact ⟨b.repr y j, by simp⟩
  · intro hx
    choose c hc using hx
    refine ⟨b.equivFun.symm c, trivial, ?_⟩
    apply b.ext_elem
    intro j
    rw [map_smul]
    change r * b.equivFun (b.equivFun.symm c) j = _
    rw [LinearEquiv.apply_symm_apply]
    exact (hc j).symm

/-- The canonical reduction has kernel exactly the uniformizer multiple of the module. -/
theorem reduce_eq_zero_iff (b : Basis ι R M) (π : R) (hπ : Irreducible π) (x : M) :
    reduce (R := R) x = 0 ↔ x ∈ π • (⊤ : Submodule R M) := by
  rw [mem_smul_top_iff b]
  constructor
  · intro hx j
    have he := congrArg (fun v => (b.baseChange (ResidueField R)).repr v j) hx
    simpa [reduce, Basis.baseChange_repr_tmul, Algebra.smul_def,
      ResidueField.algebraMap_eq, hπ.maximalIdeal_eq, Ideal.mem_span_singleton] using he
  · intro hx
    apply (b.baseChange (ResidueField R)).repr.injective
    ext j
    simpa [reduce, Basis.baseChange_repr_tmul, Algebra.smul_def,
      ResidueField.algebraMap_eq, hπ.maximalIdeal_eq, Ideal.mem_span_singleton] using hx j

/-- In diagonal bases, the intrinsic reduced layer is the diagonal reduced image. -/
theorem filtration_coordinates (f : M →ₗ[R] N) (π : R)
    (b : Basis ι R M) (c : Basis ι R N) (d : ι → R)
    (hd : ∀ j, f (b j) = d j • c j) (i : ℕ) :
    (filtration f π i).map (b.baseChange (ResidueField R)).equivFun.toLinearMap =
      diagonalFiltration π d i := by
  classical
  have hcoord (x : M) (j : ι) : c.repr (f x) j = d j * b.repr x j := by
    have he : (c.coord j).comp f = d j • b.coord j := by
      apply b.ext
      intro k
      simp only [LinearMap.comp_apply, hd, map_smul, Basis.coord_apply,
        Basis.repr_self, LinearMap.smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases h : k = j <;> simp [h]
    exact LinearMap.congr_fun he x
  have hlattice (x : M) : x ∈ lattice f π i ↔ b.equivFun x ∈ diagonalLattice π d i := by
    change f x ∈ π ^ i • (⊤ : Submodule R N) ↔ ∀ j, π ^ i ∣ d j * b.repr x j
    rw [mem_smul_top_iff c]
    simp only [hcoord]
  have hreduce (x : M) :
      (b.baseChange (ResidueField R)).equivFun (reduce x) = reduction (b.equivFun x) := by
    ext j
    simp [reduce, reduction, Basis.equivFun_apply, Basis.baseChange_repr_tmul,
      Algebra.smul_def, ResidueField.algebraMap_eq]
  ext v
  rw [filtration, Submodule.mem_map, diagonalFiltration, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hw
    exact ⟨b.equivFun x, (hlattice x).mp hx, (hreduce x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨reduce (b.equivFun.symm x), ?_, ?_⟩
    · apply Submodule.mem_map.mpr
      refine ⟨b.equivFun.symm x, ?_, rfl⟩
      rw [hlattice]
      simpa only [LinearEquiv.apply_symm_apply] using hx
    · change (b.baseChange (ResidueField R)).equivFun (reduce (b.equivFun.symm x)) = _
      simpa only [LinearEquiv.apply_symm_apply] using hreduce (b.equivFun.symm x)

/-- The dimension of the intrinsic layer in any diagonal bases. -/
theorem finrank_filtration_diagonal (f : M →ₗ[R] N) (π : R)
    (b : Basis ι R M) (c : Basis ι R N) (d : ι → R)
    (hd : ∀ j, f (b j) = d j • c j) (i : ℕ) :
    finrank (ResidueField R) (filtration f π i) =
      ({j | π ^ i ∣ d j} : Set ι).ncard := by
  rw [← finrank_diagonalFiltration π d i, ← filtration_coordinates f π b c d hd i]
  exact (Submodule.equivMapOfInjective
    (b.baseChange (ResidueField R)).equivFun.toLinearMap
    (b.baseChange (ResidueField R)).equivFun.injective (filtration f π i)).finrank_eq

/-- Smith bases with pure uniformizer powers are obtained from the actual PID theorem. -/
theorem exists_smith_bases (f : M →ₗ[R] N) (hf : Function.Injective f)
    (b₀ : Basis ι R M) (c₀ : Basis ι R N) (π : R) (hπ : Irreducible π) :
    ∃ (b : Basis ι R M) (c : Basis ι R N) (a : ι → ℕ),
      ∀ j, f (b j) = π ^ a j • c j := by
  classical
  let e : M ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf
  have hrank : finrank R (LinearMap.range f) = finrank R N :=
    e.symm.finrank_eq.trans ((finrank_eq_card_basis b₀).trans (finrank_eq_card_basis c₀).symm)
  obtain ⟨c, d, q, hq⟩ := (LinearMap.range f).exists_smith_normal_form_of_rank_eq c₀ hrank
  have hd : ∀ j, d j ≠ 0 := by
    intro j hj
    apply q.ne_zero j
    apply Subtype.ext
    simpa [hj] using hq j
  choose a u hu using fun j => eq_unit_mul_pow_irreducible (hd j) hπ
  refine ⟨q.map e.symm, c.unitsSMul u, a, ?_⟩
  intro j
  have he (z : LinearMap.range f) : f (e.symm z) = (z : N) :=
    congrArg Subtype.val (e.apply_symm_apply z)
  rw [Basis.map_apply, he, hq, hu, Basis.unitsSMul_apply]
  simp only [Units.smul_def, mul_smul, smul_comm (↑(u j) : R) (π ^ a j)]

section Determinant
variable [DecidableEq ι]

/-- The valuation of a matrix determinant is unaffected by independent basis changes. -/
theorem valuation_det_basis_invariant (f : M →ₗ[R] N)
    (b b' : Basis ι R M) (c c' : Basis ι R N) :
    addVal R (LinearMap.toMatrix b c f).det =
      addVal R (LinearMap.toMatrix b' c' f).det := by
  have hm : LinearMap.toMatrix b c f =
      LinearMap.toMatrix c' c (LinearMap.id : N →ₗ[R] N) *
        LinearMap.toMatrix b' c' f *
          LinearMap.toMatrix b b' (LinearMap.id : M →ₗ[R] M) := by
    rw [← LinearMap.toMatrix_comp b' c' c, ← LinearMap.toMatrix_comp b b' c]
    simp
  rw [hm, Matrix.det_mul, Matrix.det_mul, addVal_mul, addVal_mul]
  have hleft : addVal R (LinearMap.toMatrix c' c (LinearMap.id : N →ₗ[R] N)).det = 0 :=
    addVal_eq_zero_iff.mpr ((LinearEquiv.refl R N).isUnit_det c' c)
  have hright : addVal R (LinearMap.toMatrix b b' (LinearMap.id : M →ₗ[R] M)).det = 0 :=
    addVal_eq_zero_iff.mpr ((LinearEquiv.refl R M).isUnit_det b b')
  rw [hleft, hright, zero_add, add_zero]

/-- A pure-power diagonal map has determinant valuation equal to its exponent sum. -/
theorem valuation_det_diagonal (f : M →ₗ[R] N) (π : R) (hπ : Irreducible π)
    (b : Basis ι R M) (c : Basis ι R N) (a : ι → ℕ)
    (ha : ∀ j, f (b j) = π ^ a j • c j) :
    addVal R (LinearMap.toMatrix b c f).det = (∑ j, a j : ℕ) := by
  have hm : LinearMap.toMatrix b c f = Matrix.diagonal (fun j => π ^ a j) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [LinearMap.toMatrix_apply, ha]
    · simp [LinearMap.toMatrix_apply, ha, hij]
  rw [hm, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact hπ.addVal_pow _

/-- The finite-rank Jantzen sum formula for a genuine injective map over a DVR. -/
theorem filtration_sum_det (f : M →ₗ[R] N) (hf : Function.Injective f)
    (b₀ : Basis ι R M) (c₀ : Basis ι R N) (π : R) (hπ : Irreducible π) :
    ∃ bound : ℕ,
      (∀ i, bound ≤ i → filtration f π (i + 1) = ⊥) ∧
      ((∑ i ∈ Finset.range bound, finrank (ResidueField R) (filtration f π (i + 1)) : ℕ) : ℕ∞) =
        addVal R (LinearMap.toMatrix b₀ c₀ f).det := by
  obtain ⟨b, c, a, ha⟩ := exists_smith_bases f hf b₀ c₀ π hπ
  let bound := ∑ j, a j
  have hbound (j : ι) : a j ≤ bound :=
    Finset.single_le_sum (fun k _ => Nat.zero_le (a k)) (Finset.mem_univ j)
  have hdim (i : ℕ) : finrank (ResidueField R) (filtration f π i) =
      finrank (ResidueField R) (diagonalFiltration π (fun j => π ^ a j) i) := by
    rw [finrank_filtration_diagonal f π b c _ ha, finrank_diagonalFiltration]
  refine ⟨bound, ?_, ?_⟩
  · intro i hi
    have hzero : finrank (ResidueField R) (filtration f π (i + 1)) = 0 := by
      rw [hdim, finrank_powerFiltration π hπ]
      have hempty : ({j | i + 1 ≤ a j} : Set ι) = ∅ := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have := hbound j
        omega
      rw [hempty, Set.ncard_empty]
    let := Module.Finite.of_basis (b.baseChange (ResidueField R))
    exact Submodule.finrank_eq_zero.mp hzero
  · simp_rw [hdim]
    rw [sum_finrank_powerFiltration π hπ a bound hbound,
      valuation_det_basis_invariant f b₀ b c₀ c, valuation_det_diagonal f π hπ b c a ha]

end Determinant
end Intrinsic
end BGG.Jantzen








