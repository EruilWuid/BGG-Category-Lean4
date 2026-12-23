import BGG.Weight.RationalRootBasis
import BGG.Weight.RootPairingAffine

/-! Original-field affine root reflections have the actual rational coordinate matrices. -/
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
attribute [local instance] rationalPairingValued
local notation "PQ" => P.restrictScalars ℚ

/-- Actual original-field basis coordinates are given by the constructed rational dual vectors. -/
theorem originalBasis_coord_formula (x : M) (i : I) :
    (originalBasis P b).repr x i = P.toLinearMap x (dualVector P b i : N) := by
  have he : (originalBasis P b).coord i =
      P.toLinearMap.flip (dualVector P b i : N) := by
    apply (originalBasis P b).ext
    intro j
    change ((originalBasis P b).repr ((originalBasis P b) j)) i = _
    rw [Basis.repr_self,originalBasis_apply]
    change (Finsupp.single j (1:K)) i = P.toLinearMap (b j : M) (dualVector P b i : N)
    rw [dualVector_pairing]
    simp [Finsupp.single_apply,eq_comm]
  exact LinearMap.congr_fun he x

/-- On every rational root-span vector, actual original-field coordinates are the original rationals. -/
theorem originalBasis_repr_rational (x : P.rootSpan ℚ) (i : I) :
    (originalBasis P b).repr (x : M) i = (b.repr x i : K) := by
  rw [originalBasis_coord_formula]
  have hq : (PQ).toLinearMap x (dualVector P b i) = b.repr x i := by
    change ((PQ).flip.toPerfPair ((PQ).flip.toPerfPair.symm (b.coord i))) x = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have he := P.restrictScalars_toLinearMap_apply_apply ℚ x (dualVector P b i)
  rw [hq] at he
  exact he.symm

/-- Rational root column vectors. -/
def rootCoefficients (a : ι) (i : I) : ℚ := b.repr (P.rootSpanMem ℚ a) i

/-- Rational coroot row vectors. -/
def corootCoefficients (a : ι) (i : I) : ℚ :=
  (PQ).toLinearMap (b i) (P.corootSpanMem ℚ a)

/-- The actual original root column is precisely its rational column after scalar inclusion. -/
theorem root_coordinates (a : ι) (i : I) :
    (originalBasis P b).repr (P.root a) i = (rootCoefficients P b a i : K) :=
  originalBasis_repr_rational P b (P.rootSpanMem ℚ a) i

/-- The actual original coroot values on the basis are the rational row values. -/
theorem coroot_on_basis (a : ι) (i : I) :
    P.coroot' a (originalBasis P b i) = (corootCoefficients P b a i : K) := by
  have he := P.restrictScalars_toLinearMap_apply_apply ℚ (b i) (P.corootSpanMem ℚ a)
  simpa [originalBasis_apply,corootCoefficients,RootPairing.coroot',LinearMap.flip_apply]
    using he.symm

/-- Every original coroot is evaluated by its actual rational row matrix. -/
theorem coroot_apply_coordinates (a : ι) (x : M) :
    P.coroot' a x = ∑ i, (corootCoefficients P b a i : K) * (originalBasis P b).repr x i := by
  have he := congrArg (P.coroot' a) ((originalBasis P b).sum_repr x)
  simp only [map_sum,map_smul,smul_eq_mul,coroot_on_basis] at he
  rw [← he]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- Every genuine integer affine reflection has the exact rational rank-one coordinate formula. -/
theorem reflection_coordinates (a : ι) (n : ℤ) (x : M) (i : I) :
    (originalBasis P b).repr (BGG.RootAffine.reflection P a n x) i =
      (originalBasis P b).repr x i -
        (∑ j, (corootCoefficients P b a j : K) * (originalBasis P b).repr x j) *
          (rootCoefficients P b a i : K) + (n : K) * (rootCoefficients P b a i : K) := by
  rw [BGG.RootAffine.reflection_apply,RootPairing.reflection_apply]
  simp only [map_add,map_sub,map_smul,map_zsmul,Finsupp.add_apply,Finsupp.sub_apply,
    Finsupp.smul_apply,smul_eq_mul,zsmul_eq_mul,root_coordinates]
  rw [coroot_apply_coordinates P b]

end BGG.Weight.RationalRootBasis
