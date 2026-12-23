import BGG.Weight.IntegralRootBase
import BGG.Weight.RationalRootBaseTransport
import BGG.Verma.FiniteSimpleRationalNorm
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-! The genuine rational integral-root subsystem and its map into the full rational root space. -/

noncomputable section

namespace BGG.Weight.RationalIntegralSubsystem

open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular Verma.FiniteSimpleRationalNorm
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (ξ : H →ₗ[K] K)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance integralFintype : Fintype {a : H.root // IntegralRoot H ξ a} := Fintype.ofFinite _

local instance integralAnisotropic : (integralRootPairing H ξ).IsAnisotropic := by
  letI : (integralRootPairing H ξ).IsValuedIn ℚ := RootPairing.IsValuedIn.trans (integralRootPairing H ξ) ℚ ℤ
  exact (integralRootPairing H ξ).isAnisotropic_of_isValuedIn ℚ

/-- The integral root pairing has a genuine rational root-space realization. -/
abbrev system := (integralRootPairing H ξ).restrictScalars ℚ

/-- The rational integral subsystem has no additional proportional roots. -/
instance systemReduced : (system H ξ).IsReduced where
  eq_or_eq_neg i j h := by
    have hh : ¬ LinearIndependent K ![(integralRootPairing H ξ).root i,
        (integralRootPairing H ξ).root j] := by
      intro hi
      apply h
      apply LinearIndependent.of_comp (f := ((integralRootPairing H ξ).rootSpan ℚ).subtype)
      convert (LinearIndependent.restrict_scalars' ℚ hi) using 1
      ext k
      fin_cases k <;> rfl
    rcases RootPairing.IsReduced.eq_or_eq_neg (P := integralRootPairing H ξ) i j hh with he | he
    · exact Or.inl (Subtype.ext he)
    · exact Or.inr (Subtype.ext he)

/-- The rational integral subsystem retains the original integer Cartan entries. -/
instance systemCrystallographic : (system H ξ).IsCrystallographic where
  exists_value i j := by
    obtain ⟨n,hn⟩ := (integralRootPairing H ξ).exists_value (S := ℤ) i j
    refine ⟨n,?_⟩
    apply FaithfulSMul.algebraMap_injective ℚ K
    rw [(integralRootPairing H ξ).restrictScalars_pairing]
    simpa using hn

/-- The simple roots are the positive integral subsystem base, viewed over the rationals. -/
def base : (system H ξ).Base :=
  RationalRootBaseTransport.base (integralRootPairing H ξ) (integralAmbientBase H Δ ξ)

/-- The rational integral-root space includes linearly in the full rational root space. -/
def rootInclusion : (integralRootPairing H ξ).rootSpan ℚ →ₗ[ℚ] (rootSystem H).rootSpan ℚ :=
  Submodule.inclusion (by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ((rootSystem H).rootSpanMem ℚ i.val).property)

theorem rootInclusion_injective : Function.Injective (rootInclusion H ξ) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : (rootSystem H).rootSpan ℚ => (z : H →ₗ[K] K)) h

@[simp] theorem rootInclusion_root (α : {a : H.root // IntegralRoot H ξ a}) :
    rootInclusion H ξ ((system H ξ).root α) = (rationalPairing H).root α.val := Subtype.ext rfl

/-- The rational subsystem and ambient coroot evaluations agree on its rational root space. -/
theorem coroot_eq (α : {a : H.root // IntegralRoot H ξ a}) (x : (integralRootPairing H ξ).rootSpan ℚ) :
    (system H ξ).coroot' α x = (rationalPairing H).coroot' α.val (rootInclusion H ξ x) := by
  apply FaithfulSMul.algebraMap_injective ℚ K
  have ha := (integralRootPairing H ξ).restrictScalars_toLinearMap_apply_apply ℚ x
    ((integralRootPairing H ξ).corootSpanMem ℚ α)
  have hb := (rootSystem H).restrictScalars_toLinearMap_apply_apply ℚ (rootInclusion H ξ x)
    ((rootSystem H).corootSpanMem ℚ α.val)
  change algebraMap ℚ K ((system H ξ).coroot' α x) = _ at ha
  change algebraMap ℚ K ((rationalPairing H).coroot' α.val (rootInclusion H ξ x)) = _ at hb
  rw [ha, hb]
  rfl

/-- Under the inclusion a subsystem reflection is exactly the actual ambient reflection. -/
theorem rootInclusion_reflection (α : {a : H.root // IntegralRoot H ξ a})
    (x : (integralRootPairing H ξ).rootSpan ℚ) :
    rootInclusion H ξ ((system H ξ).reflection α x) =
      (rationalPairing H).reflection α.val (rootInclusion H ξ x) := by
  rw [RootPairing.reflection_apply, RootPairing.reflection_apply, map_sub, map_smul, rootInclusion_root, coroot_eq]

end BGG.Weight.RationalIntegralSubsystem
