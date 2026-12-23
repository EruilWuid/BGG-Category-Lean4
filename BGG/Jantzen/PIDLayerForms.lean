import BGG.Jantzen.PIDFiltration

/-! Actual divided forms and nondegenerate successive layers over a general PID. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Jantzen.PID
open Module
open scoped TensorProduct Pointwise
variable {R M ι : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]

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

theorem dividedFunctional_spec (B : M →ₗ[R] Module.Dual R M)
    (π : R) (hπ : π ≠ 0) (i : ℕ) (x : lattice B π i) :
    π ^ i • dividedFunctional B π hπ i x = B x := by
  exact Classical.choose_spec (show ∃ g : Module.Dual R M, π ^ i • g = B x from
    by obtain ⟨g, _, hg⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp x.property; exact ⟨g, hg⟩)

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

variable [IsPrincipalIdealRing R] (p : R) [Fact (Prime p)]

omit [IsPrincipalIdealRing R] in
/-- Dividing and then taking residue vanishes exactly one power deeper. -/
theorem residue_dividedForm_eq_zero_iff (B : LinearMap.BilinForm R M)
    (i : ℕ) (x y : lattice B p i) :
    residue p (dividedForm B p (Fact.out : Prime p).ne_zero i x y) = 0 ↔ p ^ (i + 1) ∣ B x y := by
  rw [residue_eq_zero_iff]
  rw [← dividedForm_spec B p (Fact.out : Prime p).ne_zero i x y, pow_succ]
  exact (mul_dvd_mul_iff_left (pow_ne_zero i (Fact.out : Prime p).ne_zero)).symm

omit [IsPrincipalIdealRing R] in
/-- The form vanishes on representatives that reduce to zero. -/
theorem dividedForm_reduction_kernel [Fintype ι] (b : Basis ι R M)
    (B : LinearMap.BilinForm R M) (hB : B.IsSymm)
    (i : ℕ) (x y : lattice B p i)
    (hx : reduce p (R := R) (x : M) = 0) :
    residue p (dividedForm B p (Fact.out : Prime p).ne_zero i x y) = 0 := by
  rw [residue_dividedForm_eq_zero_iff p B i x y]
  obtain ⟨z, _, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
    ((reduce_eq_zero_iff p b x).mp hx)
  obtain ⟨a, ha⟩ := (mem_dual_lattice_iff B p i y).mp y.property z
  refine ⟨a, ?_⟩
  rw [← hz, LinearMap.map_smul₂, smul_eq_mul, show B z (y : M) = B (y : M) z from hB.eq z y, ha, pow_succ]
  ring

omit [IsPrincipalIdealRing R] in
/-- The next reduced filtration term is always in the radical of the divided form. -/
theorem dividedForm_next_zero (B : LinearMap.BilinForm R M)
    (i : ℕ) (x y : lattice B p i)
    (hx : (x : M) ∈ lattice B p (i + 1)) :
    residue p (dividedForm B p (Fact.out : Prime p).ne_zero i x y) = 0 := by
  rw [residue_dividedForm_eq_zero_iff p B i x y]
  exact (mem_dual_lattice_iff B p (i + 1) x).mp hx y

section SmithKernel
variable [Fintype ι]

/-- Symmetry gives the next reduced term in the basis dual to an arbitrary Smith diagonal. -/
theorem filtration_dual_coordinates (B : LinearMap.BilinForm R M) (hB : B.IsSymm)
    (b e : Basis ι R M) (c : Basis ι R (Module.Dual R M)) (d : ι → R)
    (hd : ∀ j, d j ≠ 0) (ha : ∀ j, B (b j) = d j • c j)
    (he : ∀ x j, e.repr x j = c j x) (i : ℕ) :
    (filtration p B (i + 1)).map (e.baseChange (Residue p)).equivFun.toLinearMap =
      Pi.spanSubset (Residue p) {j | i < multiplicity p (d j)} := by
  classical
  let E := (e.baseChange (Residue p)).equivFun
  have hle : (filtration p B (i + 1)).map E.toLinearMap ≤
      Pi.spanSubset (Residue p) {j | i < multiplicity p (d j)} := by
    rintro v ⟨w, hw, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hw
    rw [Pi.mem_spanSubset_iff]
    intro j hj
    have hji : multiplicity p (d j) ≤ i := Nat.le_of_not_gt hj
    have hv : p ^ (i + 1) ∣ d j * c j x := by
      have := (mem_dual_lattice_iff B p (i + 1) x).mp hx (b j)
      simpa [show B x (b j) = B (b j) x from hB.eq x (b j), ha,
        LinearMap.smul_apply, smul_eq_mul] using this
    have hc : p ∣ c j x := by
      by_contra hn
      have hdiv := (Fact.out : Prime p).pow_dvd_of_dvd_mul_right (i + 1) hn hv
      have := (pow_dvd_iff_multiplicity p _ (hd j) _).mp hdiv
      omega
    change (e.baseChange (Residue p)).repr (reduce p x) j = 0
    simpa [reduce, Basis.baseChange_repr_tmul, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, he, residue_eq_zero_iff] using hc
  let := Module.Finite.of_basis (e.baseChange (Residue p))
  apply Submodule.eq_of_le_of_finrank_eq hle
  calc
    finrank (Residue p) ((filtration p B (i + 1)).map E.toLinearMap) =
        finrank (Residue p) (filtration p B (i + 1)) :=
      (Submodule.equivMapOfInjective E.toLinearMap E.injective _).finrank_eq.symm
    _ = ({j | p ^ (i + 1) ∣ d j} : Set ι).ncard :=
      finrank_filtration_diagonal p B b c d ha _
    _ = ({j | i < multiplicity p (d j)} : Set ι).ncard := by
      congr 1
      ext j
      exact (pow_dvd_iff_multiplicity p _ (hd j) _).trans Nat.succ_le_iff
    _ = _ := Pi.dim_spanSubset.symm

/-- The exact radical on integral lifts follows from Smith bases and prime-power cancellation. -/
theorem radical_lift_iff [DecidableEq ι] (b₀ : Basis ι R M)
    (B : LinearMap.BilinForm R M) (hB : B.IsSymm) (hBi : Function.Injective B)
    (i : ℕ) (x : lattice B p i) :
    (∀ y : lattice B p i, p ^ (i + 1) ∣ B x y) ↔
      reduce p (x : M) ∈ filtration p B (i + 1) := by
  classical
  let := Module.Free.of_basis b₀
  let := Module.Finite.of_basis b₀
  obtain ⟨b, c, d, hd, ha⟩ := exists_smith_bases B hBi b₀ b₀.dualBasis
  let e := c.dualBasis.map (Module.evalEquiv R M).symm
  have he (z : M) (j : ι) : e.repr z j = c j z := by
    simp [e, Basis.map_repr]
  have hcoord := filtration_dual_coordinates p B hB b e c d hd ha he i
  let E := (e.baseChange (Residue p)).equivFun
  have hmem (z : M) : reduce p z ∈ filtration p B (i + 1) ↔
      ∀ j, multiplicity p (d j) ≤ i → p ∣ c j z := by
    have ht : E (reduce p z) ∈ (filtration p B (i + 1)).map E.toLinearMap ↔
        reduce p z ∈ filtration p B (i + 1) := by simp
    rw [← ht]
    rw [hcoord, Pi.mem_spanSubset_iff]
    simp only [Set.mem_ofPred_eq, not_lt]
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro _
    change (e.baseChange (Residue p)).repr (reduce p z) j = 0 ↔ _
    simp [reduce, Basis.baseChange_repr_tmul, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, he, residue_eq_zero_iff]
  constructor
  · intro hx
    rw [hmem]
    intro j hj
    obtain ⟨q, hq, hnq⟩ := exists_prime_factor p (d j) (hd j)
    have hy : p ^ (i - multiplicity p (d j)) • b j ∈ lattice B p i := by
      rw [mem_dual_lattice_iff]
      intro z
      refine ⟨q * c j z, ?_⟩
      simp only [map_smul, ha, LinearMap.smul_apply, smul_eq_mul]
      nth_rw 2 [hq]
      rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj, mul_assoc]
    have hv := hx ⟨p ^ (i - multiplicity p (d j)) • b j, hy⟩
    have hv' : p ^ (i + 1) ∣ p ^ i * (q * c j x) := by
      have heq : B (x : M) (p ^ (i - multiplicity p (d j)) • b j) =
          p ^ i * (q * c j x) := by
        simp only [LinearMap.map_smul, smul_eq_mul,
          show B (x : M) (b j) = B (b j) (x : M) from hB.eq (x : M) (b j), ha,
          LinearMap.smul_apply]
        nth_rw 2 [hq]
        rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj, mul_assoc]
      exact heq ▸ hv
    have hdiv : p ∣ q * c j x :=
      (mul_dvd_mul_iff_left (pow_ne_zero i (Fact.out : Prime p).ne_zero)).mp
        (by simpa [pow_succ] using hv')
    exact ((Fact.out : Prime p).dvd_or_dvd hdiv).resolve_left hnq
  · intro hx y
    obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp hx
    have heq : reduce p ((x : M) - z) = 0 := by
      rw [map_sub, hzx, sub_self]
    obtain ⟨w, _, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
      ((reduce_eq_zero_iff p b₀ _).mp heq)
    have hzval := (mem_dual_lattice_iff B p (i + 1) z).mp hz y
    have hyval := (mem_dual_lattice_iff B p i y).mp y.property w
    have hwval : p ^ (i + 1) ∣ B (p • w) y := by
      obtain ⟨d, hd⟩ := hyval
      refine ⟨d, ?_⟩
      rw [LinearMap.map_smul₂, smul_eq_mul, show B w (y : M) = B (y : M) w from hB.eq w y, hd, pow_succ]
      ring
    have hxz : (x : M) = z + p • w := by rw [hw]; abel
    rw [hxz, LinearMap.map_add₂]
    exact dvd_add hzval hwval

end SmithKernel
omit [IsDomain R] [IsPrincipalIdealRing R] [Fact (Prime p)] in
/-- Reduction to the residue-field scalar extension is surjective for every module. -/
theorem reduce_surjective : Function.Surjective (reduce p (R := R) (M := M)) := by
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul a x =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      refine ⟨r • x, ?_⟩
      simp [reduce, TensorProduct.smul_tmul']
  | add x y hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u + v, map_add _ _ _⟩

/-- Scalar extension of lattice inclusion, with codomain its actual reduced image. -/
def layerProjection (B : LinearMap.BilinForm R M) (i : ℕ) :
    Residue p ⊗[R] lattice B p i →ₗ[Residue p] filtration p B i :=
  ((lattice B p i).subtype.baseChange (Residue p)).codRestrict _ (by
    intro u
    obtain ⟨x, rfl⟩ := reduce_surjective p u
    exact Submodule.mem_map.mpr ⟨x, x.property, rfl⟩)

omit [IsDomain R] [IsPrincipalIdealRing R] [Fact (Prime p)] in
@[simp] theorem layerProjection_reduce (B : LinearMap.BilinForm R M) (i : ℕ)
    (x : lattice B p i) :
    (layerProjection p B i (reduce p x) : Residue p ⊗[R] M) = reduce p (x : M) := rfl

omit [IsDomain R] [IsPrincipalIdealRing R] [Fact (Prime p)] in
theorem layerProjection_surjective (B : LinearMap.BilinForm R M) (i : ℕ) :
    Function.Surjective (layerProjection p B i) := by
  rintro ⟨v, hv⟩
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
  exact ⟨reduce p (⟨x, hx⟩ : lattice B p i), rfl⟩

omit [IsPrincipalIdealRing R] [Fact (Prime p)] in
/-- The actual reduced images form a decreasing filtration. -/
theorem filtration_antitone (B : LinearMap.BilinForm R M) :
    Antitone (filtration p B) := by
  intro i j hij
  apply Submodule.map_mono
  intro x hx
  rw [mem_dual_lattice_iff] at hx ⊢
  intro y
  exact (pow_dvd_pow p hij).trans (hx y)

/-- The genuine successive quotient of reduced images. -/
abbrev Layer (B : LinearMap.BilinForm R M) (i : ℕ) :=
  Subquotient (filtration p B i) (filtration p B (i + 1))

/-- Projection from the scalar extension of the integral lattice onto the genuine layer. -/
def layerQuotientMap (B : LinearMap.BilinForm R M) (i : ℕ) :
    Residue p ⊗[R] lattice B p i →ₗ[Residue p] Layer p B i :=
  (subquotientMap (filtration p B i) (filtration p B (i + 1))).comp (layerProjection p B i)

theorem layerQuotientMap_surjective (B : LinearMap.BilinForm R M) (i : ℕ) :
    Function.Surjective (layerQuotientMap p B i) :=
  (subquotientMap_surjective _ _).comp (layerProjection_surjective p B i)

/-- The residue-field form before quotienting by its radical. -/
def residueLatticeForm (B : LinearMap.BilinForm R M) (hp : p ≠ 0) (i : ℕ) :
    LinearMap.BilinForm (Residue p) (Residue p ⊗[R] lattice B p i) :=
  (dividedForm B p hp i).baseChange (Residue p)

omit [IsPrincipalIdealRing R] [Fact (Prime p)] in
@[simp] theorem residueLatticeForm_reduce (B : LinearMap.BilinForm R M)
    (hp : p ≠ 0) (i : ℕ) (x y : lattice B p i) :
    residueLatticeForm p B hp i (reduce p x) (reduce p y) =
      residue p (dividedForm B p hp i x y) := by
  simp [residueLatticeForm, reduce, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]

/-- The radical is exactly the kernel of the map to the actual reduced-image quotient. -/
theorem residueLatticeForm_radical [Fintype ι] [DecidableEq ι] (b : Basis ι R M)
    (B : LinearMap.BilinForm R M) (hB : B.IsSymm) (hBi : Function.Injective B)
    (i : ℕ)
    (u : Residue p ⊗[R] lattice B p i) :
    (∀ v, residueLatticeForm p B (Fact.out : Prime p).ne_zero i u v = 0) ↔ layerQuotientMap p B i u = 0 := by
  obtain ⟨x, rfl⟩ := reduce_surjective p u
  have ht : (∀ v, residueLatticeForm p B (Fact.out : Prime p).ne_zero i (reduce p x) v = 0) ↔
      ∀ y : lattice B p i, p ^ (i + 1) ∣ B x y := by
    constructor
    · intro h y
      exact (residue_dividedForm_eq_zero_iff p B i x y).mp
        (by simpa using h (reduce p y))
    · intro h v
      obtain ⟨y, rfl⟩ := reduce_surjective p v
      simpa using (residue_dividedForm_eq_zero_iff p B i x y).mpr (h y)
  rw [ht, radical_lift_iff p b B hB hBi i x]
  change _ ↔ subquotientMap (filtration p B i) (filtration p B (i + 1))
    (layerProjection p B i (reduce p x)) = 0
  rw [subquotientMap_eq_zero_iff, layerProjection_reduce]

/-- §5.6(b): the divided original form induces a symmetric nondegenerate form on J_i/J_(i+1). -/
theorem exists_layerForm [Fintype ι] [DecidableEq ι] (b : Basis ι R M)
    (B : LinearMap.BilinForm R M) (hB : B.IsSymm) (hBi : Function.Injective B)
    (i : ℕ) :
    ∃ C : LinearMap.BilinForm (Residue p) (Layer p B i),
      C.IsSymm ∧ C.Nondegenerate ∧
      ∀ x y : lattice B p i,
        C (layerQuotientMap p B i (reduce p x)) (layerQuotientMap p B i (reduce p y)) =
          residue p (dividedForm B p (Fact.out : Prime p).ne_zero i x y) := by
  obtain ⟨C, hs, hn, hc⟩ := exists_form_of_radical
    (residueLatticeForm p B (Fact.out : Prime p).ne_zero i)
    (LinearMap.BilinForm.IsSymm.baseChange (Residue p)
      (dividedForm_isSymm B hB p (Fact.out : Prime p).ne_zero i))
    (layerQuotientMap p B i) (layerQuotientMap_surjective p B i)
    (residueLatticeForm_radical p b B hB hBi i)
  refine ⟨C, hs, hn, ?_⟩
  intro x y
  rw [hc, residueLatticeForm_reduce]

end BGG.Jantzen.PID
