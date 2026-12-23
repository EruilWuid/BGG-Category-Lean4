import BGG.Lie.PolynomialKoszulMultidegree
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
namespace BGG.PolynomialKoszul
open scoped TensorProduct Classical
open Module
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The ordinary polynomial-degree projection on native polynomial-wedge tensors. -/
def coefficientComponent (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (n q d : ℕ) :
    (MvPolynomial (Fin n) R ⊗[R] (⋀[R]^q M)) →ₗ[R] MvPolynomial (Fin n) R ⊗[R] (⋀[R]^q M) :=
  TensorProduct.map (MvPolynomial.homogeneousComponent d) LinearMap.id

theorem coefficientComponent_basis {n q : ℕ} (b : Basis (Fin n) R M) (d : ℕ) (k : ChainIndex n q) :
    coefficientComponent R M n q d (chainBasis b q k) =
      if d = k.1.degree then chainBasis b q k else 0 := by
  rw [chainBasis_apply]
  simp only [coefficientComponent,TensorProduct.map_tmul,LinearMap.id_apply,
    MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial (1:R) rfl)]
  split <;> simp

theorem coefficientComponent_idem {n q : ℕ} (b : Basis (Fin n) R M) (d : ℕ)
    (x : MvPolynomial (Fin n) R ⊗[R] (⋀[R]^q M)) :
    coefficientComponent R M n q d (coefficientComponent R M n q d x) =
      coefficientComponent R M n q d x := by
  let p := coefficientComponent R M n q d
  have h : p.comp p = p := by
    apply (chainBasis b q).ext
    intro k
    simp only [LinearMap.comp_apply,p,coefficientComponent_basis]
    split <;> simp_all [coefficientComponent_basis]
  exact LinearMap.congr_fun h x

/-- A deletion converts one exterior variable to one polynomial variable. -/
theorem differential_coefficientComponent {n q : ℕ} (b : Basis (Fin n) R M) (d : ℕ)
    (x : MvPolynomial (Fin n) R ⊗[R] (⋀[R]^(q+1) M)) :
    differential b q (coefficientComponent R M n (q+1) d x) =
      coefficientComponent R M n q (d+1) (differential b q x) := by
  let D := (differential b q).restrictScalars R
  have he : D.comp (coefficientComponent R M n (q+1) d) =
      (coefficientComponent R M n q (d+1)).comp D := by
    apply (chainBasis b (q+1)).ext
    intro k
    simp only [LinearMap.comp_apply,D,LinearMap.restrictScalars_apply,
      coefficientComponent_basis,differential_chainBasis,map_sum,map_zsmul, nextIndex,
      map_add,Finsupp.degree_single,Nat.add_right_cancel_iff]
    by_cases h : d = k.1.degree <;> simp [h,differential_chainBasis,nextIndex]
  exact LinearMap.congr_fun he x

/-- No boundary has a constant-coefficient term. -/
theorem constant_component_boundary {n q : ℕ} (b : Basis (Fin n) R M)
    (x : MvPolynomial (Fin n) R ⊗[R] (⋀[R]^(q+1) M)) :
    coefficientComponent R M n q 0 (differential b q x) = 0 := by
  let D := (differential b q).restrictScalars R
  have he : (coefficientComponent R M n q 0).comp D = 0 := by
    apply (chainBasis b (q+1)).ext
    intro k
    simp [D,differential_chainBasis,coefficientComponent_basis,nextIndex]
  exact LinearMap.congr_fun he x

/-- In positive exterior degree a homogeneous cycle of coefficient degree d+1 admits a
homogeneous primitive of coefficient degree d. -/
theorem homogeneous_primitive {n q : ℕ} (b : Basis (Fin n) R M) (d : ℕ)
    (x : MvPolynomial (Fin n) R ⊗[R] (⋀[R]^(q+1) M)) (hx : differential b q x = 0)
    (hd : coefficientComponent R M n (q+1) (d+1) x = x) :
    ∃ y, coefficientComponent R M n (q+2) d y = y ∧ differential b (q+1) y = x := by
  obtain ⟨y,hy⟩ := cycle_is_boundary b x hx
  exact ⟨_,coefficientComponent_idem b d y, (differential_coefficientComponent b d y).trans
    ((congrArg (coefficientComponent R M n (q+1) (d+1)) hy).trans hd)⟩

/-- A constant-coefficient homogeneous cycle of positive exterior degree vanishes. -/
theorem constant_cycle_zero {n q : ℕ} (b : Basis (Fin n) R M)
    (x : MvPolynomial (Fin n) R ⊗[R] (⋀[R]^(q+1) M)) (hx : differential b q x = 0)
    (hd : coefficientComponent R M n (q+1) 0 x = x) : x = 0 := by
  obtain ⟨y,rfl⟩ := cycle_is_boundary b x hx
  exact hd.symm.trans (constant_component_boundary b y)
end BGG.PolynomialKoszul
