import BGG.Weight.FiniteBasis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Lie.OfAssociative

/-! Matrix representations in a finite ordinary weight basis. -/
noncomputable section
namespace BGG
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M J : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [Fintype J] [DecidableEq J]

/-- The matrix Lie representation supplied by a finite basis. -/
def representationMatrix (b : Basis J K M) : L →ₗ⁅K⁆ Matrix J J K :=
  (LinearMap.toMatrixAlgEquiv b).toAlgHom.toLieHom.comp (LieModule.toEnd K L M)

@[simp] theorem representationMatrix_apply (b : Basis J K M) (x : L) (i j : J) :
    representationMatrix b x i j = b.repr ⁅x,b j⁆ i := by
  exact LinearMap.toMatrixAlgEquiv_apply b (LieModule.toEnd K L M x) i j

/-- On the Cartan, a weight basis gives the diagonal matrix of its weights. -/
theorem representationMatrix_diagonal (H : LieSubalgebra K L)
    (b : Basis J K M) (χ : J → H →ₗ[K] K)
    (hb : ∀ (j : J) (h : H), ⁅(h:L),b j⁆ = χ j h • b j) (h : H) :
    representationMatrix b (h:L) = Matrix.diagonal (fun j => χ j h) := by
  ext i j
  rw [representationMatrix_apply, hb]
  simp only [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i=j <;> simp [hij, eq_comm]

end BGG
