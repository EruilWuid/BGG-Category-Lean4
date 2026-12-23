import BGG.Jantzen.LayerForms
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! Actual divisibility filtrations at a prime element of a general PID. -/
noncomputable section
namespace BGG.Jantzen.PID
open Module
open scoped TensorProduct Pointwise
variable {R ι : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [Fintype ι]

/-- The actual quotient by the principal prime ideal. -/
abbrev Residue (p : R) := R ⧸ Ideal.span ({p} : Set R)

/-- A prime element generates a maximal ideal in a PID. -/
instance primeIdealMaximal (p : R) [Fact (Prime p)] :
    (Ideal.span ({p} : Set R)).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (Fact.out : Prime p).irreducible

/-- The actual quotient by the prime is a field. -/
instance residueField (p : R) [Fact (Prime p)] : Field (Residue p) :=
  Ideal.Quotient.field _

/-- The actual quotient map modulo the chosen prime. -/
abbrev residue (p : R) : R →+* Residue p := Ideal.Quotient.mk _

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- Reduction of a scalar vanishes precisely when the prime divides it. -/
theorem residue_eq_zero_iff (p x : R) : residue p x = 0 ↔ p ∣ x := by
  exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

variable (p : R) [Fact (Prime p)]

/-- Coordinatewise reduction to the actual residue field. -/
def reduction : (ι → R) →ₛₗ[residue p] (ι → Residue p) where
  toFun x j := residue p (x j)
  map_add' x y := by ext j; exact map_add _ _ _
  map_smul' c x := by ext j; exact map_mul _ _ _

/-- The lattice defined by divisibility of each diagonal coordinate. -/
def diagonalLattice (d : ι → R) (i : ℕ) : Submodule R (ι → R) where
  carrier := {x | ∀ j, p ^ i ∣ d j * x j}
  zero_mem' := by simp
  add_mem' hx hy j := by simpa [mul_add] using dvd_add (hx j) (hy j)
  smul_mem' c x hx j := by
    simpa [Pi.smul_apply, smul_eq_mul, mul_left_comm] using dvd_mul_of_dvd_right (hx j) c

/-- The image of the divisibility lattice under reduction, not a stipulated filtration. -/
def diagonalFiltration (d : ι → R) (i : ℕ) :
    Submodule (Residue p) (ι → Residue p) :=
  (diagonalLattice p d i).map (reduction p)

omit [IsPrincipalIdealRing R] in
/-- The reduced image is exactly the coordinate subspace where the diagonal is divisible. -/
theorem diagonalFiltration_eq (d : ι → R) (i : ℕ) :
    diagonalFiltration p d i =
      Pi.spanSubset (Residue p) {j | p ^ i ∣ d j} := by
  classical
  ext v
  rw [diagonalFiltration, Submodule.mem_map, Pi.mem_spanSubset_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ j hj
    change residue p (x j) = 0
    by_contra hn
    have hnd : ¬ p ∣ x j := by simpa only [← residue_eq_zero_iff] using hn
    exact hj ((Fact.out : Prime p).pow_dvd_of_dvd_mul_right i hnd (hx j))
  · intro hv
    choose x hx using fun j => Ideal.Quotient.mk_surjective (v j)
    refine ⟨fun j => if p ^ i ∣ d j then x j else 0, ?_, ?_⟩
    · intro j
      dsimp only
      split_ifs with h
      · exact dvd_mul_of_dvd_left h _
      · simp
    · ext j
      by_cases h : p ^ i ∣ d j
      · simp [reduction, h, hx]
      · simpa [reduction, h] using (hv j h).symm

/-- The residue-field dimension counts the surviving diagonal coordinates. -/
theorem finrank_diagonalFiltration (d : ι → R) (i : ℕ) :
    finrank (Residue p) (diagonalFiltration p d i) =
      ({j | p ^ i ∣ d j} : Set ι).ncard := by
  rw [diagonalFiltration_eq, Pi.dim_spanSubset]

section Intrinsic
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The canonical reduction into the scalar extension to the residue field. -/
def reduce : M →ₛₗ[residue p] (Residue p ⊗[R] M) where
  toFun x := 1 ⊗ₜ[R] x
  map_add' x y := TensorProduct.tmul_add _ _ _
  map_smul' c x := by
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
    congr 1


/-- Jantzen's reduced layer is the actual image of the divisibility lattice. -/
def filtration (f : M →ₗ[R] N) (i : ℕ) :
    Submodule (Residue p) (Residue p ⊗[R] M) :=
  (lattice f p i).map (reduce p)

omit [IsDomain R] [IsPrincipalIdealRing R] [Fact (Prime p)] in
/-- The canonical reduction has kernel exactly the uniformizer multiple of the module. -/
theorem reduce_eq_zero_iff (b : Basis ι R M) (x : M) :
    reduce p (R := R) x = 0 ↔ x ∈ p • (⊤ : Submodule R M) := by
  rw [mem_smul_top_iff b]
  constructor
  · intro hx j
    have he := congrArg (fun v => (b.baseChange (Residue p)).repr v j) hx
    simpa [reduce, Basis.baseChange_repr_tmul, Algebra.smul_def,
      residue_eq_zero_iff] using he
  · intro hx
    apply (b.baseChange (Residue p)).repr.injective
    ext j
    simpa [reduce, Basis.baseChange_repr_tmul, Algebra.smul_def,
      residue_eq_zero_iff] using hx j

omit [IsDomain R] [IsPrincipalIdealRing R] [Fact (Prime p)] in
/-- In diagonal bases, the intrinsic reduced layer is the diagonal reduced image. -/
theorem filtration_coordinates (f : M →ₗ[R] N) 
    (b : Basis ι R M) (c : Basis ι R N) (d : ι → R)
    (hd : ∀ j, f (b j) = d j • c j) (i : ℕ) :
    (filtration p f i).map (b.baseChange (Residue p)).equivFun.toLinearMap =
      diagonalFiltration p d i := by
  classical
  have hcoord (x : M) (j : ι) : c.repr (f x) j = d j * b.repr x j := by
    have he : (c.coord j).comp f = d j • b.coord j := by
      apply b.ext
      intro k
      simp only [LinearMap.comp_apply, hd, map_smul, Basis.coord_apply,
        Basis.repr_self, LinearMap.smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases h : k = j <;> simp [h]
    exact LinearMap.congr_fun he x
  have hlattice (x : M) : x ∈ lattice f p i ↔ b.equivFun x ∈ diagonalLattice p d i := by
    change f x ∈ p ^ i • (⊤ : Submodule R N) ↔ ∀ j, p ^ i ∣ d j * b.repr x j
    rw [mem_smul_top_iff c]
    simp only [hcoord]
  have hreduce (x : M) :
      (b.baseChange (Residue p)).equivFun (reduce p x) = reduction p (b.equivFun x) := by
    ext j
    simp [reduce, reduction, Basis.equivFun_apply, Basis.baseChange_repr_tmul,
      Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  ext v
  rw [filtration, Submodule.mem_map, diagonalFiltration, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hw
    exact ⟨b.equivFun x, (hlattice x).mp hx, (hreduce x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨reduce p (b.equivFun.symm x), ?_, ?_⟩
    · apply Submodule.mem_map.mpr
      refine ⟨b.equivFun.symm x, ?_, rfl⟩
      rw [hlattice]
      simpa only [LinearEquiv.apply_symm_apply] using hx
    · change (b.baseChange (Residue p)).equivFun (reduce p (b.equivFun.symm x)) = _
      simpa only [LinearEquiv.apply_symm_apply] using hreduce (b.equivFun.symm x)

/-- The dimension of the intrinsic layer in any diagonal bases. -/
theorem finrank_filtration_diagonal (f : M →ₗ[R] N) 
    (b : Basis ι R M) (c : Basis ι R N) (d : ι → R)
    (hd : ∀ j, f (b j) = d j • c j) (i : ℕ) :
    finrank (Residue p) (filtration p f i) =
      ({j | p ^ i ∣ d j} : Set ι).ncard := by
  rw [← finrank_diagonalFiltration p d i, ← filtration_coordinates p f b c d hd i]
  exact (Submodule.equivMapOfInjective
    (b.baseChange (Residue p)).equivFun.toLinearMap
    (b.baseChange (Residue p)).equivFun.injective (filtration p f i)).finrank_eq

/-- Smith bases with nonzero diagonal coefficients, over the original PID. -/
theorem exists_smith_bases (f : M →ₗ[R] N) (hf : Function.Injective f)
    (b₀ : Basis ι R M) (c₀ : Basis ι R N) :
    ∃ (b : Basis ι R M) (c : Basis ι R N) (d : ι → R),
      (∀ j, d j ≠ 0) ∧ ∀ j, f (b j) = d j • c j := by
  classical
  let e : M ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf
  have hrank : finrank R (LinearMap.range f) = finrank R N :=
    e.symm.finrank_eq.trans ((finrank_eq_card_basis b₀).trans (finrank_eq_card_basis c₀).symm)
  obtain ⟨c, d, q, hq⟩ := (LinearMap.range f).exists_smith_normal_form_of_rank_eq c₀ hrank
  refine ⟨q.map e.symm, c, d, ?_, ?_⟩
  · intro j hj
    apply q.ne_zero j
    apply Subtype.ext
    simpa [hj] using hq j
  · intro j
    have he (z : LinearMap.range f) : f (e.symm z) = (z : N) :=
      congrArg Subtype.val (e.apply_symm_apply z)
    rw [Basis.map_apply, he, hq]

/-- Prime-power divisibility of a nonzero coefficient is its finite multiplicity bound. -/
theorem pow_dvd_iff_multiplicity (x : R) (hx : x ≠ 0) (i : ℕ) :
    p ^ i ∣ x ↔ i ≤ multiplicity p x :=
  (FiniteMultiplicity.of_prime_left (Fact.out : Prime p) hx).pow_dvd_iff_le_multiplicity

/-- The factor remaining after removing the maximal prime power is not divisible by the prime. -/
theorem exists_prime_factor (x : R) (hx : x ≠ 0) :
    ∃ q : R, x = p ^ multiplicity p x * q ∧ ¬ p ∣ q :=
  (FiniteMultiplicity.of_prime_left (Fact.out : Prime p) hx).exists_eq_pow_mul_and_not_dvd

/-- Finite double counting of the actual surviving diagonal coordinates. -/
theorem sum_finrank_diagonalFiltration (d : ι → R) (hd : ∀ j, d j ≠ 0)
    (N : ℕ) (hN : ∀ j, multiplicity p (d j) ≤ N) :
    ∑ i ∈ Finset.range N, finrank (Residue p) (diagonalFiltration p d (i + 1)) =
      ∑ j, multiplicity p (d j) := by
  classical
  have hdim (i : ℕ) : finrank (Residue p) (diagonalFiltration p d (i + 1)) =
      ∑ j, if i + 1 ≤ multiplicity p (d j) then 1 else 0 := by
    rw [finrank_diagonalFiltration]
    simp only [pow_dvd_iff_multiplicity p _ (hd _)]
    simp [Set.ncard_eq_toFinset_card', Finset.sum_boole]
  simp_rw [hdim]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_boole]
  have hf : (Finset.range N).filter (fun i => i + 1 ≤ multiplicity p (d j)) =
      Finset.range (multiplicity p (d j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have := hN j
    omega
  rw [hf, Finset.card_range]
  rfl

section Determinant
variable [DecidableEq ι]

omit [IsPrincipalIdealRing R] in
/-- Prime multiplicity of a determinant is unchanged by independent basis changes. -/
theorem emultiplicity_det_basis_invariant (f : M →ₗ[R] N)
    (b b' : Basis ι R M) (c c' : Basis ι R N) :
    emultiplicity p (LinearMap.toMatrix b c f).det =
      emultiplicity p (LinearMap.toMatrix b' c' f).det := by
  have hm : LinearMap.toMatrix b c f =
      LinearMap.toMatrix c' c (LinearMap.id : N →ₗ[R] N) *
        LinearMap.toMatrix b' c' f *
          LinearMap.toMatrix b b' (LinearMap.id : M →ₗ[R] M) := by
    rw [← LinearMap.toMatrix_comp b' c' c, ← LinearMap.toMatrix_comp b b' c]
    simp
  rw [hm, Matrix.det_mul, Matrix.det_mul, emultiplicity_mul (Fact.out : Prime p),
    emultiplicity_mul (Fact.out : Prime p)]
  have hleft : emultiplicity p (LinearMap.toMatrix c' c (LinearMap.id : N →ₗ[R] N)).det = 0 :=
    emultiplicity_of_isUnit_right (Fact.out : Prime p).not_isUnit
      ((LinearEquiv.refl R N).isUnit_det c' c)
  have hright : emultiplicity p (LinearMap.toMatrix b b' (LinearMap.id : M →ₗ[R] M)).det = 0 :=
    emultiplicity_of_isUnit_right (Fact.out : Prime p).not_isUnit
      ((LinearEquiv.refl R M).isUnit_det b b')
  rw [hleft, hright, zero_add, add_zero]

/-- A nonzero Smith diagonal computes determinant multiplicity over the original PID. -/
theorem emultiplicity_det_diagonal (f : M →ₗ[R] N)
    (b : Basis ι R M) (c : Basis ι R N) (d : ι → R) (hd : ∀ j, d j ≠ 0)
    (ha : ∀ j, f (b j) = d j • c j) :
    emultiplicity p (LinearMap.toMatrix b c f).det = (∑ j, multiplicity p (d j) : ℕ) := by
  have hm : LinearMap.toMatrix b c f = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [LinearMap.toMatrix_apply, ha]
    · simp [LinearMap.toMatrix_apply, ha, hij]
  rw [hm, Matrix.det_diagonal, Finset.emultiplicity_prod (Fact.out : Prime p)]
  simp only [(FiniteMultiplicity.of_prime_left (Fact.out : Prime p) (hd _)).emultiplicity_eq_multiplicity]
  simp

/-- Humphreys 5.6(a) for an actual injective map over any PID at any prime element. -/
theorem filtration_sum_det (f : M →ₗ[R] N) (hf : Function.Injective f)
    (b₀ : Basis ι R M) (c₀ : Basis ι R N) :
    ∃ bound : ℕ,
      (∀ i, bound ≤ i → filtration p f (i + 1) = ⊥) ∧
      ((∑ i ∈ Finset.range bound, finrank (Residue p) (filtration p f (i + 1)) : ℕ) : ℕ∞) =
        emultiplicity p (LinearMap.toMatrix b₀ c₀ f).det := by
  obtain ⟨b, c, d, hd, ha⟩ := exists_smith_bases f hf b₀ c₀
  let bound := ∑ j, multiplicity p (d j)
  have hbound (j : ι) : multiplicity p (d j) ≤ bound :=
    Finset.single_le_sum (fun k _ => Nat.zero_le (multiplicity p (d k))) (Finset.mem_univ j)
  have hdim (i : ℕ) : finrank (Residue p) (filtration p f i) =
      finrank (Residue p) (diagonalFiltration p d i) := by
    rw [finrank_filtration_diagonal p f b c d ha, finrank_diagonalFiltration]
  refine ⟨bound, ?_, ?_⟩
  · intro i hi
    have hzero : finrank (Residue p) (filtration p f (i + 1)) = 0 := by
      rw [hdim, finrank_diagonalFiltration]
      have hempty : ({j | p ^ (i + 1) ∣ d j} : Set ι) = ∅ := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          pow_dvd_iff_multiplicity p _ (hd j)]
        have := hbound j
        omega
      rw [hempty, Set.ncard_empty]
    let := Module.Finite.of_basis (b.baseChange (Residue p))
    exact Submodule.finrank_eq_zero.mp hzero
  · simp_rw [hdim]
    rw [sum_finrank_diagonalFiltration p d hd bound hbound,
      emultiplicity_det_basis_invariant p f b₀ b c₀ c,
      emultiplicity_det_diagonal p f b c d hd ha]

end Determinant
end Intrinsic
end BGG.Jantzen.PID

