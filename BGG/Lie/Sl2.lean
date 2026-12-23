import Mathlib.Algebra.Lie.Classical
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

namespace BGG.Sl2

attribute [local instance 100] LieRing.ofAssociativeRing

abbrev Algebra := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ

def e : Algebra := LieAlgebra.SpecialLinear.single 0 1 (by decide) 1
def f : Algebra := LieAlgebra.SpecialLinear.single 1 0 (by decide) 1
def h : Algebra := LieAlgebra.SpecialLinear.singleSubSingle 0 1 1

theorem diagonal (x : Algebra) : x.val 1 1 = -x.val 0 0 := by
  have hx : Matrix.trace x.val = 0 := x.property
  simp only [Matrix.trace, Fin.sum_univ_two] at hx
  exact eq_neg_of_add_eq_zero_right hx

theorem decompose (x : Algebra) :
    x = x.val 0 0 • h + x.val 0 1 • e + x.val 1 0 • f := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e, f, h, Matrix.single, diagonal]

@[simp] theorem lie_h_e : ⁅h, e⁆ = (2 : ℂ) • e := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h, e, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single] <;> norm_num

@[simp] theorem lie_h_f : ⁅h, f⁆ = (-2 : ℂ) • f := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h, f, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single] <;> norm_num

@[simp] theorem lie_e_f : ⁅e, f⁆ = h := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h, e, f, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single]

theorem lieHom_ext {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {φ ψ : Algebra →ₗ⁅ℂ⁆ L} (hh : φ h = ψ h) (he : φ e = ψ e)
    (hf : φ f = ψ f) : φ = ψ := by
  ext x
  rw [decompose x]
  simp only [map_add, map_smul, hh, he, hf]
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

def linear (H E F : Module.End ℂ M) : Algebra →ₗ[ℂ] Module.End ℂ M where
  toFun x := x.val 0 0 • H + x.val 0 1 • E + x.val 1 0 • F
  map_add' x y := by simp [add_smul]; abel
  map_smul' c x := by simp [mul_smul, smul_add]

@[simp] theorem linear_e (H E F : Module.End ℂ M) : linear H E F e = E := by
  simp [linear, e, Matrix.single]
@[simp] theorem linear_f (H E F : Module.End ℂ M) : linear H E F f = F := by
  simp [linear, f, Matrix.single]
@[simp] theorem linear_h (H E F : Module.End ℂ M) : linear H E F h = H := by
  simp [linear, h, Matrix.single]

def representation (H E F : Module.End ℂ M)
    (hHE : ⁅H, E⁆ = (2 : ℂ) • E)
    (hHF : ⁅H, F⁆ = (-2 : ℂ) • F)
    (hEF : ⁅E, F⁆ = H) : Algebra →ₗ⁅ℂ⁆ Module.End ℂ M where
  toLinearMap := linear H E F
  map_lie' {x} {y} := by
    have hEH : ⁅E, H⁆ = -(2 : ℂ) • E := by rw [← lie_skew E H, hHE, neg_smul]
    have hFH : ⁅F, H⁆ = (2 : ℂ) • F := by rw [← lie_skew F H, hHF]; module
    have hFE : ⁅F, E⁆ = -H := by rw [← lie_skew F E, hEF]
    change linear H E F ⁅x, y⁆ = ⁅linear H E F x, linear H E F y⁆
    simp only [linear, LinearMap.coe_mk, AddHom.coe_mk,
      LieAlgebra.SpecialLinear.sl_bracket, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, diagonal, add_lie, lie_add, smul_lie, lie_smul,
      lie_self, hHE, hHF, hEF, hEH, hFH, hFE]
    module

@[simp] theorem representation_e (H E F : Module.End ℂ M) (hHE hHF hEF) :
    representation H E F hHE hHF hEF e = E := linear_e H E F
@[simp] theorem representation_f (H E F : Module.End ℂ M) (hHE hHF hEF) :
    representation H E F hHE hHF hEF f = F := linear_f H E F
@[simp] theorem representation_h (H E F : Module.End ℂ M) (hHE hHF hEF) :
    representation H E F hHE hHF hEF h = H := linear_h H E F

end BGG.Sl2

#print axioms BGG.Sl2.representation






