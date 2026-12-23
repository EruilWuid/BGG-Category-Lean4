import BGG.Lie.Triangular
import Mathlib.Algebra.Lie.Basis.Base

/-! Triangular decomposition directly from a base of the Cartan root system. -/
noncomputable section
namespace BGG.Lie.RootTriangular
open LieAlgebra LieAlgebra.IsKilling Module
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

/-- The generator basis is obtained from the root-system base by the proved
existence theorem; it is not an additional assumption. -/
def generatorBasis : LieAlgebra.Basis Δ.support H :=
  (LieAlgebra.exists_basis_of_base Δ).choose

@[simp] theorem generatorBasis_matrix : (generatorBasis H Δ).A = Δ.cartanMatrix :=
  (LieAlgebra.exists_basis_of_base Δ).choose_spec.1

@[simp] theorem generatorBasis_h (i : Δ.support) :
    (generatorBasis H Δ).h i = (rootSystem H).coroot i :=
  (LieAlgebra.exists_basis_of_base Δ).choose_spec.2 i

/-- The constructed generators have exactly the prescribed simple roots. -/
theorem generatorBasis_baseSupp (i : Δ.support) :
    (generatorBasis H Δ).baseSupp i = (rootSystem H).root i := by
  let B := generatorBasis H Δ
  let c : Module.Basis Δ.support K H :=
    (Module.Basis.span B.linInd).map (LinearEquiv.ofEq _ _ B.coe_cartan_eq_span).symm
  apply c.ext
  intro j
  have hc : c j = B.h' j := by
    apply Subtype.ext
    simp [c, LieAlgebra.Basis.h']
    rfl
  rw [hc]
  change B.baseSupp i (B.h' j) = (rootSystem H).root i (B.h' j)
  rw [B.baseSupp_apply_h']
  have hj : B.h' j = (rootSystem H).coroot j :=
    Subtype.ext (generatorBasis_h H Δ j)
  rw [hj]
  change ((generatorBasis H Δ).A i j : K) = _
  rw [generatorBasis_matrix]
  change algebraMap ℤ K (Δ.cartanMatrix i j) = _
  rw [RootPairing.Base.cartanMatrix, RootPairing.Base.algebraMap_cartanMatrixIn_apply]
  rfl
/-- The negative-root Lie subalgebra constructed from the given simple roots. -/
abbrev nNeg : LieSubalgebra K L := Triangular.nNeg (generatorBasis H Δ)
/-- The positive-root Lie subalgebra constructed from the given simple roots. -/
abbrev nPos : LieSubalgebra K L := Triangular.nPos (generatorBasis H Δ)
/-- The upper Borel constructed from the given simple roots. -/
abbrev bPos : LieSubalgebra K L := Triangular.bPos (generatorBasis H Δ)
/-- The lower Borel constructed from the given simple roots. -/
abbrev bNeg : LieSubalgebra K L := Triangular.bNeg (generatorBasis H Δ)

/-- Triangular decomposition of a finite-dimensional split semisimple Lie algebra
relative to its Cartan subalgebra and a chosen root-system base. -/
def triangularEquiv : ((nNeg H Δ × H) × nPos H Δ) ≃ₗ[K] L :=
  Triangular.triangularEquiv (generatorBasis H Δ)

@[simp] theorem triangularEquiv_apply (x : (nNeg H Δ × H) × nPos H Δ) :
    triangularEquiv H Δ x = (x.1.1 : L) + (x.1.2 : L) + (x.2 : L) := rfl

/-- Positive generators span precisely the positive integral root spaces. -/
theorem nPos_eq_rootSpace_sum :
    (nPos H Δ).toSubmodule =
      (⨆ (n : Δ.support → ℕ) (_ : n ≠ 0),
        LieAlgebra.rootSpace H (∑ i, n i • (rootSystem H).root i)).toSubmodule := by
  simpa only [nPos, generatorBasis_baseSupp] using
    Triangular.nPos_eq_rootSpace_sum (generatorBasis H Δ)

/-- Negative generators span precisely the negative integral root spaces. -/
theorem nNeg_eq_rootSpace_sum :
    (nNeg H Δ).toSubmodule =
      (⨆ (n : Δ.support → ℕ) (_ : n ≠ 0),
        LieAlgebra.rootSpace H (∑ i, n i • -(rootSystem H).root i)).toSubmodule := by
  simpa only [nNeg, Pi.neg_apply, generatorBasis_baseSupp, LinearMap.coe_neg] using
    Triangular.nNeg_eq_rootSpace_sum (generatorBasis H Δ)

/-- The negative-root and upper-Borel decomposition for Verma induction. -/
def negativeBorelEquiv : (nNeg H Δ × bPos H Δ) ≃ₗ[K] L :=
  Triangular.negativeBorelEquiv (generatorBasis H Δ)

@[simp] theorem negativeBorelEquiv_apply (x : nNeg H Δ × bPos H Δ) :
    negativeBorelEquiv H Δ x = (x.1 : L) + (x.2 : L) :=
  Triangular.negativeBorelEquiv_apply (generatorBasis H Δ) x

end BGG.Lie.RootTriangular






