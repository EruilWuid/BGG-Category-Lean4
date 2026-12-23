import BGG.Examples.Sl2.QuotientWeights
import BGG.Examples.Sl2.GeneralHighestWeight
import BGG.Enveloping.ContravariantForm
import Mathlib.LinearAlgebra.Basis.Bilinear

/-! Explicit contravariant matrix for the ordinary transpose in rank one (§3.14). -/
set_option Elab.async false
noncomputable section
namespace BGG.Sl2
open BGG.Sl2.Verma Matrix
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

/-- The actual matrix transpose interchanges e and f and fixes h. -/
def matrixTranspose : LieAntiInvolution ℂ Algebra where
  toLinearMap :=
    { toFun := fun x => ⟨x.valᵀ,by
        change Matrix.trace (x.valᵀ) = 0
        rw [Matrix.trace_transpose]
        exact x.property⟩
      map_add' := by intro x y; apply Subtype.ext; exact Matrix.transpose_add _ _
      map_smul' := by intro c x; apply Subtype.ext; exact Matrix.transpose_smul _ _ }
  involutive := by intro x; apply Subtype.ext; exact Matrix.transpose_transpose _
  map_lie := by
    intro x y
    apply Subtype.ext
    change (x.val*y.val - y.val*x.val)ᵀ = y.valᵀ*x.valᵀ - x.valᵀ*y.valᵀ
    rw [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul]

@[simp] theorem transpose_e : matrixTranspose.toLinearMap e = f := by
  apply Subtype.ext
  change e.valᵀ = f.val
  simp [e,f]

@[simp] theorem transpose_f : matrixTranspose.toLinearMap f = e :=
  transpose_e ▸ matrixTranspose.involutive e

@[simp] theorem transpose_h : matrixTranspose.toLinearMap h = h := by
  apply Subtype.ext
  change h.valᵀ = h.val
  simp [h]

theorem transpose_diagonal (t : diagonalSubalgebra) :
    matrixTranspose.toLinearMap (t : Algebra) = t := by
  conv_lhs => rw [diagonal_eq_smul t,map_smul,transpose_h]
  exact (diagonal_eq_smul t).symm

variable (z : ℂ)

/-- Diagonal coefficients on the vectors fⁿv, normalized by the top value one. -/
def normCoefficient (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, ((j:ℂ)+1)*(z-j)

@[simp] theorem normCoefficient_succ (n : ℕ) :
    normCoefficient z (n+1) = ((n:ℂ)+1)*(z-n) * normCoefficient z n := by
  rw [normCoefficient,Finset.prod_range_succ,mul_comm,normCoefficient]

def explicitForm : LinearMap.BilinForm ℂ (Delta z) :=
  (quotientBasis z).constr ℂ (fun i => normCoefficient z i • (quotientBasis z).coord i)

theorem explicitForm_monomial (i j : ℕ) :
    explicitForm z (monomial z i) (monomial z j) =
      if i = j then normCoefficient z i else 0 := by
  rw [← quotientBasis_apply,← quotientBasis_apply,explicitForm,Module.Basis.constr_basis,
    LinearMap.smul_apply,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
  split_ifs <;> simp_all

theorem explicitForm_top : explicitForm z (generator z) (generator z) = 1 := by
  simpa [normCoefficient] using explicitForm_monomial z 0 0

theorem explicitForm_symm (x y : Delta z) : explicitForm z x y = explicitForm z y x := by
  have hs : explicitForm z = (explicitForm z).flip := by
    apply LinearMap.ext_basis (quotientBasis z) (quotientBasis z)
    intro i j
    change _ = explicitForm z (quotientBasis z j) (quotientBasis z i)
    rw [quotientBasis_apply,quotientBasis_apply,explicitForm_monomial,explicitForm_monomial]
    split_ifs <;> grind
  exact LinearMap.congr_fun (LinearMap.congr_fun hs x) y

private theorem adjoint_on_basis (a b : Algebra)
    (he : ∀ i j, explicitForm z (ι a • monomial z i) (monomial z j) =
      explicitForm z (monomial z i) (ι b • monomial z j)) (x y : Delta z) :
    explicitForm z (ι a • x) y = explicitForm z x (ι b • y) := by
  let l := _root_.Algebra.lsmul ℂ ℂ (Delta z) (ι a)
  let r := _root_.Algebra.lsmul ℂ ℂ (Delta z) (ι b)
  have h' : (explicitForm z).compl₁₂ l LinearMap.id = (explicitForm z).compl₁₂ LinearMap.id r := by
    apply LinearMap.ext_basis (quotientBasis z) (quotientBasis z)
    intro i j
    rw [quotientBasis_apply,quotientBasis_apply]
    exact he i j
  exact LinearMap.congr_fun (LinearMap.congr_fun h' x) y

theorem adjoint_h (x y : Delta z) : explicitForm z (ι h • x) y = explicitForm z x (ι h • y) := by
  apply adjoint_on_basis z h h _ x y
  intro i j
  rw [h_monomial,h_monomial,map_smul,LinearMap.smul_apply,map_smul,explicitForm_monomial]
  split_ifs with h
  · rw [h]
  · simp

theorem adjoint_e (x y : Delta z) : explicitForm z (ι e • x) y = explicitForm z x (ι f • y) := by
  apply adjoint_on_basis z e f _ x y
  intro i j
  rw [f_monomial]
  cases i with
  | zero =>
    rw [explicitForm_monomial,monomial_zero,e_generator,map_zero,LinearMap.zero_apply]
    simp
  | succ i =>
    rw [e_monomial_succ,map_smul,LinearMap.smul_apply,explicitForm_monomial,explicitForm_monomial]
    simp only [Nat.add_right_cancel_iff,normCoefficient_succ,smul_eq_mul]
    split_ifs <;> simp

theorem adjoint_f (x y : Delta z) : explicitForm z (ι f • x) y = explicitForm z x (ι e • y) := by
  rw [explicitForm_symm,← adjoint_e,explicitForm_symm]

def explicitContravariant : ContravariantForm (M := Delta z) matrixTranspose where
  bilin := explicitForm z
  symmetric := explicitForm_symm z
  contravariant := by
    apply IsContravariant.of_lie
    intro a x y
    change explicitForm z (ι a • x) y = explicitForm z x (ι (matrixTranspose.toLinearMap a) • y)
    rw [decompose a]
    simp only [map_add,map_smul,add_smul,smul_assoc,LinearMap.add_apply,LinearMap.smul_apply,
      transpose_h,transpose_e,transpose_f,adjoint_h,adjoint_e,adjoint_f]

end BGG.Sl2
