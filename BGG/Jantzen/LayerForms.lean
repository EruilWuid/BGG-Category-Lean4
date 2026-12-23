import BGG.Jantzen.SmithFiltration
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-! Divided integral forms and their actual residue layers over a DVR. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Jantzen
open IsLocalRing IsDiscreteValuationRing Module
open scoped TensorProduct Pointwise
variable {R M ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M]

local instance layer_residue_surj : RingHomSurjective (residue R) := ⟨residue_surjective⟩

/-- Divisibility of a functional is equivalent to divisibility of all its values. -/
theorem mem_dual_lattice_iff (B : M →ₗ[R] Module.Dual R M)
    (π : R) (i : ℕ) (x : M) :
    x ∈ lattice B π i ↔ ∀ y, π ^ i ∣ B x y := by
  constructor
  · intro hx
    obtain ⟨g, _, hg⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    intro y
    exact ⟨g y, (LinearMap.congr_fun hg y).symm⟩
  · intro hx
    classical
    by_cases hp : π ^ i = 0
    · have hz : B x = 0 := by ext y; simpa [hp] using hx y
      change B x ∈ π ^ i • (⊤ : Submodule R (Module.Dual R M))
      simp [hz]
    · choose g hg using hx
      let f : Module.Dual R M :=
        { toFun := g
          map_add' := fun x y => mul_left_cancel₀ hp (by rw [← hg, mul_add, ← hg, ← hg]; exact map_add _ _ _)
          map_smul' := fun r y => mul_left_cancel₀ hp (by
            change π ^ i * g (r • y) = π ^ i * (r * g y)
            rw [← hg, mul_left_comm, ← hg]
            exact map_smul (B x) r y) }
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨f, trivial, by ext y; exact (hg y).symm⟩

/-- Multiplication by the dividing power has a unique inverse on the divisibility lattice. -/
def dividedFunctional (B : M →ₗ[R] Module.Dual R M) (π : R) (hπ : π ≠ 0) (i : ℕ) :
    lattice B π i →ₗ[R] Module.Dual R M := by
  classical
  have hex (x : lattice B π i) : ∃ g : Module.Dual R M, π ^ i • g = B x := by
    obtain ⟨g, _, hg⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp x.property
    exact ⟨g, hg⟩
  let g := fun x => Classical.choose (hex x)
  have hg (x) : π ^ i • g x = B x := Classical.choose_spec (hex x)
  exact
    { toFun := g
      map_add' := fun x y => smul_right_injective _ (pow_ne_zero i hπ) (by
        change π ^ i • g (x + y) = π ^ i • (g x + g y)
        rw [smul_add, hg, hg, hg]; exact map_add B _ _)
      map_smul' := fun r x => smul_right_injective _ (pow_ne_zero i hπ) (by
        change π ^ i • g (r • x) = π ^ i • (r • g x)
        rw [smul_comm, hg, hg]; exact map_smul B r (x : M)) }

theorem dividedFunctional_spec (B : M →ₗ[R] Module.Dual R M)
    (π : R) (hπ : π ≠ 0) (i : ℕ) (x : lattice B π i) :
    π ^ i • dividedFunctional B π hπ i x = B x := by
  exact Classical.choose_spec (show ∃ g : Module.Dual R M, π ^ i • g = B x from
    by obtain ⟨g, _, hg⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp x.property; exact ⟨g, hg⟩)

/-- The integral form obtained by dividing the original form on the divisibility lattice. -/
def dividedForm (B : LinearMap.BilinForm R M) (π : R) (hπ : π ≠ 0) (i : ℕ) :
    LinearMap.BilinForm R (lattice B π i) :=
  { toFun := fun x => (dividedFunctional B π hπ i x).comp (lattice B π i).subtype
    map_add' := by intro x y; ext z; simp
    map_smul' := by intro r x; ext z; simp }

theorem dividedForm_spec (B : LinearMap.BilinForm R M)
    (π : R) (hπ : π ≠ 0) (i : ℕ) (x y : lattice B π i) :
    π ^ i * dividedForm B π hπ i x y = B x y := by
  exact LinearMap.congr_fun (dividedFunctional_spec B π hπ i x) y

/-- Symmetry survives actual division; it is not an extra input on the new form. -/
theorem dividedForm_isSymm (B : LinearMap.BilinForm R M) (hB : B.IsSymm)
    (π : R) (hπ : π ≠ 0) (i : ℕ) : (dividedForm B π hπ i).IsSymm := by
  constructor
  intro x y
  apply mul_left_cancel₀ (pow_ne_zero i hπ)
  change π ^ i * dividedForm B π hπ i x y = π ^ i * dividedForm B π hπ i y x
  rw [dividedForm_spec, dividedForm_spec]
  exact hB.eq _ _

/-- Dividing and then taking residue vanishes exactly one power deeper. -/
theorem residue_dividedForm_eq_zero_iff (B : LinearMap.BilinForm R M)
    (π : R) (hπ : Irreducible π) (i : ℕ) (x y : lattice B π i) :
    residue R (dividedForm B π hπ.ne_zero i x y) = 0 ↔ π ^ (i + 1) ∣ B x y := by
  rw [residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
  rw [← dividedForm_spec B π hπ.ne_zero i x y, pow_succ]
  exact (mul_dvd_mul_iff_left (pow_ne_zero i hπ.ne_zero)).symm

/-- The form vanishes on representatives that reduce to zero. -/
theorem dividedForm_reduction_kernel [Fintype ι] (b : Basis ι R M)
    (B : LinearMap.BilinForm R M) (hB : B.IsSymm)
    (π : R) (hπ : Irreducible π) (i : ℕ) (x y : lattice B π i)
    (hx : reduce (R := R) (x : M) = 0) :
    residue R (dividedForm B π hπ.ne_zero i x y) = 0 := by
  rw [residue_dividedForm_eq_zero_iff B π hπ i x y]
  obtain ⟨z, _, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
    ((reduce_eq_zero_iff b π hπ x).mp hx)
  obtain ⟨a, ha⟩ := (mem_dual_lattice_iff B π i y).mp y.property z
  refine ⟨a, ?_⟩
  rw [← hz, LinearMap.map_smul₂, smul_eq_mul, show B z (y : M) = B (y : M) z from hB.eq z y, ha, pow_succ]
  ring

/-- The next reduced filtration term is always in the radical of the divided form. -/
theorem dividedForm_next_zero (B : LinearMap.BilinForm R M)
    (π : R) (hπ : Irreducible π) (i : ℕ) (x y : lattice B π i)
    (hx : (x : M) ∈ lattice B π (i + 1)) :
    residue R (dividedForm B π hπ.ne_zero i x y) = 0 := by
  rw [residue_dividedForm_eq_zero_iff B π hπ i x y]
  exact (mem_dual_lattice_iff B π (i + 1) x).mp hx y

section SmithKernel
variable [Fintype ι]

/-- Symmetry identifies the next reduced layer with a zero-coordinate space in the dual basis. -/
theorem filtration_dual_coordinates (B : LinearMap.BilinForm R M) (hB : B.IsSymm)
    (π : R) (hπ : Irreducible π) (b e : Basis ι R M)
    (c : Basis ι R (Module.Dual R M)) (a : ι → ℕ)
    (ha : ∀ j, B (b j) = π ^ a j • c j)
    (he : ∀ x j, e.repr x j = c j x) (i : ℕ) :
    (filtration B π (i + 1)).map (e.baseChange (ResidueField R)).equivFun.toLinearMap =
      Pi.spanSubset (ResidueField R) {j | i < a j} := by
  classical
  let E := (e.baseChange (ResidueField R)).equivFun
  have hle : (filtration B π (i + 1)).map E.toLinearMap ≤
      Pi.spanSubset (ResidueField R) {j | i < a j} := by
    rintro v ⟨w, hw, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hw
    rw [Pi.mem_spanSubset_iff]
    intro j hj
    have hji : a j ≤ i := Nat.le_of_not_gt hj
    have hv : π ^ (i + 1) ∣ π ^ a j * c j x := by
      have := (mem_dual_lattice_iff B π (i + 1) x).mp hx (b j)
      simpa [show B x (b j) = B (b j) x from hB.eq x (b j), ha, LinearMap.smul_apply, smul_eq_mul] using this
    have hv' : π ^ (a j + 1) ∣ π ^ a j * c j x :=
      (pow_dvd_pow π (Nat.add_le_add_right hji 1)).trans hv
    have hc : π ∣ c j x := (mul_dvd_mul_iff_left (pow_ne_zero (a j) hπ.ne_zero)).mp
      (by simpa [pow_succ] using hv')
    change (e.baseChange (ResidueField R)).repr (reduce x) j = 0
    simpa [reduce, Basis.baseChange_repr_tmul, Algebra.smul_def,
      ResidueField.algebraMap_eq, he, hπ.maximalIdeal_eq, Ideal.mem_span_singleton] using hc
  let := Module.Finite.of_basis (e.baseChange (ResidueField R))
  apply Submodule.eq_of_le_of_finrank_eq hle
  calc
    finrank (ResidueField R) ((filtration B π (i + 1)).map E.toLinearMap) =
        finrank (ResidueField R) (filtration B π (i + 1)) :=
      (Submodule.equivMapOfInjective E.toLinearMap E.injective _).finrank_eq.symm
    _ = ({j | π ^ (i + 1) ∣ π ^ a j} : Set ι).ncard :=
      finrank_filtration_diagonal B π b c _ ha _
    _ = ({j | i < a j} : Set ι).ncard := by
      congr 1
      ext j
      exact (pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit).trans Nat.succ_le_iff
    _ = _ := Pi.dim_spanSubset.symm

/-- The exact radical criterion on lifts, derived from Smith bases and symmetry. -/
theorem radical_lift_iff [DecidableEq ι] (b₀ : Basis ι R M)
    (B : LinearMap.BilinForm R M) (hB : B.IsSymm) (hBi : Function.Injective B)
    (π : R) (hπ : Irreducible π) (i : ℕ) (x : lattice B π i) :
    (∀ y : lattice B π i, π ^ (i + 1) ∣ B x y) ↔
      reduce (R := R) (x : M) ∈ filtration B π (i + 1) := by
  classical
  let := Module.Free.of_basis b₀
  let := Module.Finite.of_basis b₀
  obtain ⟨b, c, a, ha⟩ := exists_smith_bases B hBi b₀ b₀.dualBasis π hπ
  let e := c.dualBasis.map (Module.evalEquiv R M).symm
  have he (z : M) (j : ι) : e.repr z j = c j z := by
    simp [e, Basis.map_repr]
  have hcoord := filtration_dual_coordinates B hB π hπ b e c a ha he i
  let E := (e.baseChange (ResidueField R)).equivFun
  have hmem (z : M) : reduce (R := R) z ∈ filtration B π (i + 1) ↔
      ∀ j, a j ≤ i → π ∣ c j z := by
    have ht : E (reduce z) ∈ (filtration B π (i + 1)).map E.toLinearMap ↔
        reduce z ∈ filtration B π (i + 1) := by simp
    rw [← ht]
    rw [hcoord, Pi.mem_spanSubset_iff]
    simp only [Set.mem_ofPred_eq, not_lt]
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro _
    change (e.baseChange (ResidueField R)).repr (reduce z) j = 0 ↔ _
    simp [reduce, Basis.baseChange_repr_tmul, Algebra.smul_def,
      ResidueField.algebraMap_eq, he, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
  constructor
  · intro hx
    rw [hmem]
    intro j hj
    have hy : π ^ (i - a j) • b j ∈ lattice B π i := by
      rw [mem_dual_lattice_iff]
      intro z
      refine ⟨c j z, ?_⟩
      simp only [map_smul, ha, LinearMap.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
    have hv := hx ⟨π ^ (i - a j) • b j, hy⟩
    have hv' : π ^ (i + 1) ∣ π ^ i * c j x := by
      simpa only [LinearMap.map_smul, smul_eq_mul, show B (x : M) (b j) = B (b j) (x : M) from hB.eq (x : M) (b j), ha,
        LinearMap.smul_apply, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj] using hv
    exact (mul_dvd_mul_iff_left (pow_ne_zero i hπ.ne_zero)).mp (by
      simpa [pow_succ] using hv')
  · intro hx y
    obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp hx
    have heq : reduce (R := R) ((x : M) - z) = 0 := by
      rw [map_sub, hzx, sub_self]
    obtain ⟨w, _, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
      ((reduce_eq_zero_iff b₀ π hπ _).mp heq)
    have hzval := (mem_dual_lattice_iff B π (i + 1) z).mp hz y
    have hyval := (mem_dual_lattice_iff B π i y).mp y.property w
    have hwval : π ^ (i + 1) ∣ B (π • w) y := by
      obtain ⟨d, hd⟩ := hyval
      refine ⟨d, ?_⟩
      rw [LinearMap.map_smul₂, smul_eq_mul, show B w (y : M) = B (y : M) w from hB.eq w y, hd, pow_succ]
      ring
    have hxz : (x : M) = z + π • w := by rw [hw]; abel
    rw [hxz, LinearMap.map_add₂]
    exact dvd_add hzval hwval

end SmithKernel
/-- Reduction to the residue-field scalar extension is surjective for every module. -/
theorem reduce_surjective : Function.Surjective (reduce (R := R) (M := M)) := by
  intro v
  induction v using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul a x =>
      obtain ⟨r, rfl⟩ := residue_surjective a
      refine ⟨r • x, ?_⟩
      simp [reduce, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
        Algebra.smul_def, ResidueField.algebraMap_eq]
  | add x y hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u + v, map_add _ _ _⟩

/-- Scalar extension of lattice inclusion, with codomain its actual reduced image. -/
def layerProjection (B : LinearMap.BilinForm R M) (π : R) (i : ℕ) :
    ResidueField R ⊗[R] lattice B π i →ₗ[ResidueField R] filtration B π i :=
  ((lattice B π i).subtype.baseChange (ResidueField R)).codRestrict _ (by
    intro u
    obtain ⟨x, rfl⟩ := reduce_surjective u
    exact Submodule.mem_map.mpr ⟨x, x.property, rfl⟩)

@[simp] theorem layerProjection_reduce (B : LinearMap.BilinForm R M) (π : R) (i : ℕ)
    (x : lattice B π i) :
    (layerProjection B π i (reduce x) : ResidueField R ⊗[R] M) = reduce (x : M) := rfl

theorem layerProjection_surjective (B : LinearMap.BilinForm R M) (π : R) (i : ℕ) :
    Function.Surjective (layerProjection B π i) := by
  rintro ⟨v, hv⟩
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
  exact ⟨reduce (⟨x, hx⟩ : lattice B π i), rfl⟩

/-- The actual reduced images form a decreasing filtration. -/
theorem filtration_antitone (B : LinearMap.BilinForm R M) (π : R) :
    Antitone (filtration B π) := by
  intro i j hij
  apply Submodule.map_mono
  intro x hx
  rw [mem_dual_lattice_iff] at hx ⊢
  intro y
  exact (pow_dvd_pow π hij).trans (hx y)

/-- The quotient of one subspace by the pullback of another subspace. -/
abbrev Subquotient {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (U W : Submodule k V) := (↥U) ⧸ W.comap U.subtype

/-- The canonical map from a subspace to its subquotient. -/
def subquotientMap {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (U W : Submodule k V) : U →ₗ[k] Subquotient U W := (W.comap U.subtype).mkQ

theorem subquotientMap_surjective {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (U W : Submodule k V) : Function.Surjective (subquotientMap U W) :=
  Submodule.mkQ_surjective _

theorem subquotientMap_eq_zero_iff {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (U W : Submodule k V) (x : U) : subquotientMap U W x = 0 ↔ (x : V) ∈ W :=
  Submodule.Quotient.mk_eq_zero _

/-- The genuine successive quotient of reduced images. -/
abbrev Layer (B : LinearMap.BilinForm R M) (π : R) (i : ℕ) :=
  Subquotient (filtration B π i) (filtration B π (i + 1))

/-- Projection from the scalar extension of the integral lattice onto the genuine layer. -/
def layerQuotientMap (B : LinearMap.BilinForm R M) (π : R) (i : ℕ) :
    ResidueField R ⊗[R] lattice B π i →ₗ[ResidueField R] Layer B π i :=
  (subquotientMap (filtration B π i) (filtration B π (i + 1))).comp (layerProjection B π i)

theorem layerQuotientMap_surjective (B : LinearMap.BilinForm R M) (π : R) (i : ℕ) :
    Function.Surjective (layerQuotientMap B π i) :=
  (subquotientMap_surjective _ _).comp (layerProjection_surjective B π i)

/-- The residue-field form before quotienting by its radical. -/
def residueLatticeForm (B : LinearMap.BilinForm R M) (π : R) (hπ : π ≠ 0) (i : ℕ) :
    LinearMap.BilinForm (ResidueField R) (ResidueField R ⊗[R] lattice B π i) :=
  (dividedForm B π hπ i).baseChange (ResidueField R)

@[simp] theorem residueLatticeForm_reduce (B : LinearMap.BilinForm R M)
    (π : R) (hπ : π ≠ 0) (i : ℕ) (x y : lattice B π i) :
    residueLatticeForm B π hπ i (reduce x) (reduce y) =
      residue R (dividedForm B π hπ i x y) := by
  simp [residueLatticeForm, reduce, Algebra.smul_def, ResidueField.algebraMap_eq]

/-- The radical is exactly the kernel of the map to the actual reduced-image quotient. -/
theorem residueLatticeForm_radical [Fintype ι] [DecidableEq ι] (b : Basis ι R M)
    (B : LinearMap.BilinForm R M) (hB : B.IsSymm) (hBi : Function.Injective B)
    (π : R) (hπ : Irreducible π) (i : ℕ)
    (u : ResidueField R ⊗[R] lattice B π i) :
    (∀ v, residueLatticeForm B π hπ.ne_zero i u v = 0) ↔ layerQuotientMap B π i u = 0 := by
  obtain ⟨x, rfl⟩ := reduce_surjective u
  have ht : (∀ v, residueLatticeForm B π hπ.ne_zero i (reduce x) v = 0) ↔
      ∀ y : lattice B π i, π ^ (i + 1) ∣ B x y := by
    constructor
    · intro h y
      exact (residue_dividedForm_eq_zero_iff B π hπ i x y).mp
        (by simpa using h (reduce y))
    · intro h v
      obtain ⟨y, rfl⟩ := reduce_surjective v
      simpa using (residue_dividedForm_eq_zero_iff B π hπ i x y).mpr (h y)
  rw [ht, radical_lift_iff b B hB hBi π hπ i x]
  change _ ↔ subquotientMap (filtration B π i) (filtration B π (i + 1))
    (layerProjection B π i (reduce x)) = 0
  rw [subquotientMap_eq_zero_iff, layerProjection_reduce]

section Descent
variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- A symmetric form descends nondegenerately along a surjection with exactly its radical as kernel. -/
theorem exists_form_of_radical (Q : LinearMap.BilinForm k V) (hQ : Q.IsSymm)
    (p : V →ₗ[k] W) (hp : Function.Surjective p)
    (hrad : ∀ x, (∀ y, Q x y = 0) ↔ p x = 0) :
    ∃ C : LinearMap.BilinForm k W, C.IsSymm ∧ C.Nondegenerate ∧
      ∀ x y, C (p x) (p y) = Q x y := by
  have hk : p.ker ≤ Q.ker := by
    intro x hx
    ext y
    exact (hrad x).mpr hx y
  have hk' : p.ker ≤ Q.flip.ker := by
    intro x hx
    ext y
    exact (show Q y x = Q x y from hQ.eq y x).trans ((hrad x).mpr hx y)
  let D := Q.liftQ₂ p.ker p.ker hk hk'
  let e := p.quotKerEquivOfSurjective hp
  let C := (D.compl₂ e.symm.toLinearMap).comp e.symm.toLinearMap
  have hc (x y : V) : C (p x) (p y) = Q x y := by
    change D (e.symm (p x)) (e.symm (p y)) = _
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply,
      LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  have hs : C.IsSymm := by
    constructor
    intro x y
    obtain ⟨x, rfl⟩ := hp x
    obtain ⟨y, rfl⟩ := hp y
    change C (p x) (p y) = C (p y) (p x)
    rw [hc, hc]
    exact hQ.eq x y
  refine ⟨C, hs, ?_, hc⟩
  rw [hs.isRefl.nondegenerate_iff_separatingLeft]
  intro x hx
  obtain ⟨x, rfl⟩ := hp x
  apply (hrad x).mp
  intro y
  rw [← hc]
  exact hx (p y)
end Descent

/-- §5.6(b): the divided original form induces a symmetric nondegenerate form on J_i/J_(i+1). -/
theorem exists_layerForm [Fintype ι] [DecidableEq ι] (b : Basis ι R M)
    (B : LinearMap.BilinForm R M) (hB : B.IsSymm) (hBi : Function.Injective B)
    (π : R) (hπ : Irreducible π) (i : ℕ) :
    ∃ C : LinearMap.BilinForm (ResidueField R) (Layer B π i),
      C.IsSymm ∧ C.Nondegenerate ∧
      ∀ x y : lattice B π i,
        C (layerQuotientMap B π i (reduce x)) (layerQuotientMap B π i (reduce y)) =
          residue R (dividedForm B π hπ.ne_zero i x y) := by
  obtain ⟨C, hs, hn, hc⟩ := exists_form_of_radical
    (residueLatticeForm B π hπ.ne_zero i)
    (LinearMap.BilinForm.IsSymm.baseChange (ResidueField R)
      (dividedForm_isSymm B hB π hπ.ne_zero i))
    (layerQuotientMap B π i) (layerQuotientMap_surjective B π i)
    (residueLatticeForm_radical b B hB hBi π hπ i)
  refine ⟨C, hs, hn, ?_⟩
  intro x y
  rw [hc, residueLatticeForm_reduce]

end BGG.Jantzen
