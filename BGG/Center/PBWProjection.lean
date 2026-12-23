import BGG.Enveloping.PBW.Blocks
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! Multiplicativity on the center of a projection obtained from a PBW factorization. -/
noncomputable section
namespace BGG.Center.PBWProjection
open TensorProduct
variable {K A N B C : Type*} [CommRing K] [Ring A] [Ring N] [Ring B] [Ring C]
  [Algebra K A] [Algebra K N] [Algebra K B] [Algebra K C]
  (n : N →ₐ[K] A) (b : B →ₐ[K] A)
  (ε : N →ₐ[K] K) (χ : B →ₐ[K] C)
  (e : N ⊗[K] B ≃ₗ[K] A)
  (he : ∀ x y, e (x ⊗ₜ[K] y) = n x * b y)

def contraction : N ⊗[K] B →ₗ[K] C :=
  (TensorProduct.lid K C).toLinearMap.comp
    (TensorProduct.map ε.toLinearMap χ.toLinearMap)

@[simp] theorem contraction_tmul (x : N) (y : B) :
    contraction ε χ (x ⊗ₜ[K] y) = ε x • χ y := by simp [contraction]

/-- Projection by augmenting the negative factor and applying the Borel quotient. -/
def projection : A →ₗ[K] C := (contraction ε χ).comp e.symm.toLinearMap

include he in
@[simp] theorem projection_factor (x : N) (y : B) :
    projection ε χ e (n x * b y) = ε x • χ y := by
  rw [← he]
  simp [projection]

include he in
theorem projection_one : projection ε χ e 1 = 1 := by
  simpa using projection_factor n b ε χ e he 1 1

include he in
theorem projection_left (x : N) (a : A) :
    projection ε χ e (n x * a) = ε x • projection ε χ e a := by
  obtain ⟨t,rfl⟩ := e.surjective a
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y z =>
    rw [he, ← mul_assoc, ← map_mul, projection_factor n b ε χ e he,
      projection_factor n b ε χ e he, map_mul, mul_smul]
  | add s t hs ht => simp only [map_add, mul_add, hs, ht, smul_add]

include he in
theorem projection_right (a : A) (y : B) :
    projection ε χ e (a * b y) = projection ε χ e a * χ y := by
  obtain ⟨t,rfl⟩ := e.surjective a
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x z =>
    rw [he, mul_assoc, ← map_mul, projection_factor n b ε χ e he,
      projection_factor n b ε χ e he, map_mul, smul_mul_assoc]
  | add s t hs ht => simp only [map_add, add_mul, hs, ht]

include he in
/-- A central left factor can pass all negative PBW factors before projection. -/
theorem projection_mul_of_central {z : A} (hz : ∀ a : A, a*z = z*a) (a : A) :
    projection ε χ e (z*a) = projection ε χ e z * projection ε χ e a := by
  obtain ⟨t,rfl⟩ := e.surjective a
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [he, ← mul_assoc, ← hz (n x), mul_assoc, projection_left n b ε χ e he,
      projection_right n b ε χ e he, projection_factor n b ε χ e he,
      mul_smul_comm]
  | add s t hs ht => simp only [map_add, mul_add, hs, ht]

include he in
/-- The PBW projection restricts to an algebra homomorphism on the center. -/
def centerHom : Subalgebra.center K A →ₐ[K] C where
  toFun z := projection ε χ e z
  map_zero' := map_zero _
  map_one' := projection_one n b ε χ e he
  map_add' x y := map_add _ _ _
  map_mul' x y := projection_mul_of_central n b ε χ e he
    (Subalgebra.mem_center_iff.mp x.property) y
  commutes' r := by
    change projection ε χ e (algebraMap K A r) = algebraMap K C r
    simpa [Algebra.smul_def, projection_one n b ε χ e he] using
      (projection ε χ e).map_smul r (1 : A)

end BGG.Center.PBWProjection

