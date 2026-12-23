import Mathlib.LinearAlgebra.RootSystem.BaseChange
import Mathlib.LinearAlgebra.RootSystem.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic

/-! A rational root-span basis is still a basis in the original coefficient field. -/
noncomputable section
namespace BGG.Weight.RationalRootBasis
open Module
open scoped BigOperators
variable {ι I K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [Module ℚ M] [IsScalarTower ℚ K M]
  [AddCommGroup N] [Module K N] [Module ℚ N] [IsScalarTower ℚ K N]
  [Fintype I] [DecidableEq I]
  (P : RootPairing ι K M N) [P.IsRootSystem] [P.IsCrystallographic]
  (b : Basis I ℚ (P.rootSpan ℚ))
local instance rationalPairingValued : P.IsValuedIn ℚ := RootPairing.IsValuedIn.trans P ℚ ℤ
local notation "PQ" => P.restrictScalars ℚ

/-- Rational dual basis vectors are actual rational combinations of coroots. -/
def dualVector (i : I) : P.corootSpan ℚ :=
  (PQ).flip.toPerfPair.symm (b.coord i)

/-- The perfect restricted pairing gives actual Kronecker values in the original field. -/
theorem dualVector_pairing (i j : I) :
    P.toLinearMap (b j : M) (dualVector P b i : N) = if i=j then 1 else 0 := by
  have hq : (PQ).toLinearMap (b j) (dualVector P b i) =
      (if i=j then 1 else 0 : ℚ) := by
    change ((PQ).flip.toPerfPair ((PQ).flip.toPerfPair.symm (b.coord i))) (b j) = _
    rw [LinearEquiv.apply_symm_apply]
    simp [Basis.coord_apply,Finsupp.single_apply,eq_comm]
  have he := P.restrictScalars_toLinearMap_apply_apply ℚ (b j) (dualVector P b i)
  rw [hq] at he
  simpa using he.symm

/-- Actual original-field coordinate functionals, built from the rational dual vectors. -/
def coordinateMap : M →ₗ[K] (I → K) :=
  LinearMap.pi (fun i => P.toLinearMap.flip (dualVector P b i : N))

/-- The rational basis is mapped to the standard original-field coordinate basis. -/
theorem coordinateMap_basis (j : I) :
    coordinateMap P b (b j : M) = Pi.basisFun K I j := by
  ext i
  change P.toLinearMap (b j : M) (dualVector P b i : N) = _
  rw [dualVector_pairing]
  simp [Pi.basisFun_apply,Pi.single_apply,eq_comm]

/-- Original-field independence follows from the actual dual coordinate maps. -/
theorem original_linearIndependent : LinearIndependent K (fun i => (b i : M)) := by
  apply LinearIndependent.of_comp (coordinateMap P b)
  have he : coordinateMap P b ∘ (fun i => (b i : M)) = Pi.basisFun K I :=
    funext (coordinateMap_basis P b)
  rw [he]
  exact (Pi.basisFun K I).linearIndependent

/-- Rational spanning of the original roots gives spanning over the original field. -/
theorem original_span_eq_top : Submodule.span K (Set.range (fun i => (b i : M))) = ⊤ := by
  apply le_antisymm le_top
  rw [← RootPairing.IsRootSystem.span_root_eq_top (P := P)]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  have he := congrArg (fun x : P.rootSpan ℚ => (x : M))
    (b.sum_repr (P.rootSpanMem ℚ a))
  simp only [Submodule.coe_sum,Submodule.coe_smul] at he
  rw [← he]
  apply Submodule.sum_mem
  intro i _
  rw [← Rat.cast_smul_eq_qsmul K]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- The actual basis over the original coefficient field. -/
def originalBasis : Basis I K M :=
  Basis.mk (original_linearIndependent P b) (by rw [original_span_eq_top])

@[simp] theorem originalBasis_apply (i : I) : originalBasis P b i = (b i : M) :=
  Basis.mk_apply _ _ i

end BGG.Weight.RationalRootBasis
