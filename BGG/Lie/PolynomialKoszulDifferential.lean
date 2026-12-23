import BGG.Lie.PolynomialKoszulIncidence
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Polynomial-linear Koszul maps and their signed native wedge-basis matrices. -/
noncomputable section
namespace BGG.PolynomialKoszul
open scoped TensorProduct
open PolynomialKoszulFiber
variable {I R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
local notation "P" => MvPolynomial I R

/-- Linear extension of the assignment of one polynomial variable to each basis vector. -/
def variableMap (b : Module.Basis I R M) : M →ₗ[R] P := b.constr R MvPolynomial.X

@[simp] theorem variableMap_basis (b : Module.Basis I R M) (i : I) :
    variableMap b (b i) = MvPolynomial.X i := b.constr_basis R _ i

/-- Multiply by the distinguished vector's variable before alternating the remaining wedge. -/
def slot (b : Module.Basis I R M) (q : ℕ) :
    M →ₗ[R] AlternatingMap R M (P ⊗[R] (⋀[R]^q M)) (Fin q) where
  toFun x := (TensorProduct.mk R P _ (variableMap b x)).compAlternatingMap
    (exteriorPower.ιMulti R q)
  map_add' x y := by ext v; simp [TensorProduct.add_tmul]
  map_smul' c x := by ext v; simp [TensorProduct.smul_tmul']

/-- The alternating sum of deletions descends to the native exterior power. -/
def wedgeMap (b : Module.Basis I R M) (q : ℕ) : (⋀[R]^(q+1) M) →ₗ[R] P ⊗[R] (⋀[R]^q M) :=
  exteriorPower.alternatingMapLinearEquiv (AlternatingMap.alternatizeUncurryFin (slot b q))

theorem wedgeMap_wedge (b : Module.Basis I R M) (q : ℕ) (v : Fin (q+1) → M) :
    wedgeMap b q (exteriorPower.ιMulti R (q+1) v) =
      ∑ j : Fin (q+1), (-1 : ℤ)^j.val •
        (variableMap b (v j) ⊗ₜ[R] exteriorPower.ιMulti R q (j.removeNth v)) := by
  simp [wedgeMap, AlternatingMap.alternatizeUncurryFin_apply, slot]

/-- The polynomial-linear Koszul differential for the variables of a based module. -/
def differential (b : Module.Basis I R M) (q : ℕ) :
    (P ⊗[R] (⋀[R]^(q+1) M)) →ₗ[P] P ⊗[R] (⋀[R]^q M) :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton P _ (wedgeMap b q))

theorem differential_tmul_wedge (b : Module.Basis I R M) (q : ℕ) (p : P) (v : Fin (q+1) → M) :
    differential b q (p ⊗ₜ[R] exteriorPower.ιMulti R (q+1) v) =
      ∑ j : Fin (q+1), (-1 : ℤ)^j.val •
        ((p * variableMap b (v j)) ⊗ₜ[R] exteriorPower.ιMulti R q (j.removeNth v)) := by
  change p • wedgeMap b q (exteriorPower.ιMulti R (q+1) v) = _
  rw [wedgeMap_wedge, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_comm p, TensorProduct.smul_tmul', smul_eq_mul]

/-- Each basis tensor maps to the signed sum of actual exterior basis vectors with a slot removed. -/
theorem differential_basis [LinearOrder I] (b : Module.Basis I R M) (q : ℕ)
    (p : P) (S : Set.powersetCard I (q+1)) :
    differential b q (p ⊗ₜ[R] b.exteriorPower (q+1) S) =
      ∑ j : Fin (q+1), (-1 : ℤ)^j.val •
        ((p * MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm S j)) ⊗ₜ[R]
          b.exteriorPower q (eraseSlot S j)) := by
  rw [exteriorPower.basis_apply (R := R) (n := q+1) (b := b) (s := S), exteriorPower.ιMulti_family, differential_tmul_wedge]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_apply, variableMap_basis]
  rw [← wedge_removeNth_basis b S j] <;>
    rfl

/-- A fixed-multidegree face tensor in the original polynomial and exterior modules. -/
def faceTensor {n q : ℕ} (b : Module.Basis (Fin n) R M) (α : Fin n → ℕ) (r : R)
    (s : {s : Face n // degree s = q}) : MvPolynomial (Fin n) R ⊗[R] (⋀[R]^q M) :=
  MvPolynomial.monomial (exponent α (bit s.val)) r ⊗ₜ[R]
    b.exteriorPower q (faceEquivPowersetCard n q s)

/-- The actual differential on a monomial-wedge column has the computed Boolean incidence coefficients. -/
theorem differential_faceTensor {n q : ℕ} (b : Module.Basis (Fin n) R M) (α : Fin n → ℕ)
    (hα : ∀ i, 0 < α i) (r : R) (s : {s : Face n // degree s = q+1}) :
    let S := faceEquivPowersetCard n (q+1) s
    differential b q (faceTensor b α r s) =
      ∑ j : Fin (q+1), let t := (faceEquivPowersetCard n q).symm (eraseSlot S j)
        boundary R n (point R s.val) t.val • faceTensor b α r t := by
  intro S
  unfold faceTensor
  rw [differential_basis]
  apply Finset.sum_congr rfl
  intro j _
  let e := Set.powersetCard.ofFinEmbEquiv.symm S
  let t := (faceEquivPowersetCard n q).symm (eraseSlot S j)
  have hm : e j ∈ support s.val :=
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).1 ⟨j,rfl⟩
  have hp := X_mul_face_monomial R α s.val (e j) (Finset.mem_filter.mp hm).2 (hα _) r
  rw [mul_comm] at hp
  change (-1:ℤ)^j.val • ((_ * MvPolynomial.X (e j)) ⊗ₜ[R] b.exteriorPower q (eraseSlot S j)) =
    boundary R n (point R s.val) t.val •
      (MvPolynomial.monomial (exponent α (bit t.val)) r ⊗ₜ[R] b.exteriorPower q _)
  rw [hp, show bit t.val = _ from bits_eraseSlot s j,
    show boundary R n (point R s.val) t.val = _ from boundary_point_slot R s j,
    Equiv.apply_symm_apply]
  rw [← Int.cast_smul_eq_zsmul R]
  simp [e, S]
end BGG.PolynomialKoszul
