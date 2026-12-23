import BGG.Lie.FiniteRepresentationSplitting
import BGG.Enveloping.TensorAction
import BGG.Verma.Dominant

/-! Highest vectors in finite modules give split copies of the associated simple module. -/
noncomputable section
namespace BGG.Verma
open LieAlgebra.IsKilling BGG.Lie.RootTriangular Module
open scoped TensorProduct Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "HW" => HighestWeightQuotient.IsHighestWeight H (nPos H Δ)
local notation "V" => SimpleQuotient H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {M N : Type u} [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M] [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N] [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]

omit [IsAlgClosed K] in
/-- The canonical generator of every simple quotient satisfies the highest-weight relations. -/
theorem simpleGenerator_highest (lam : Wt) : HW lam (simpleGenerator H Δ lam) := by
  refine ⟨?_,simpleGenerator_weight H Δ lam⟩
  intro x
  change UniversalEnvelopingAlgebra.ι K (x : L) •
    (maximalSubmodule H Δ lam).mkQ (generator H Δ lam) = 0
  rw [← map_smul,HighestWeightQuotient.positive_generator,map_zero]

/-- The map from a Verma module to a finite module associated with a nonzero
highest vector factors through an actual split inclusion of the simple quotient. -/
theorem finite_highestWeight_summand [Module.Finite K M] (lam : Wt) {v : M}
    (hv : v ≠ 0) (hw : HW lam v) :
    ∃ i : V lam →ₗ[U] M, ∃ p : M →ₗ[U] V lam,
      p.comp i = LinearMap.id ∧ i (simpleGenerator H Δ lam) = v := by
  let f : Space H Δ lam →ₗ[U] M := HighestWeightQuotient.lift H (nPos H Δ) lam hw
  have hgen : f (generator H Δ lam) = v := HighestWeightQuotient.lift_generator _ _ _ _
  let : Module.Finite K f.range :=
    Module.Finite.of_injective (f.range.subtype.restrictScalars K) f.range.subtype_injective
  let : Nontrivial f.range :=
    ⟨⟨⟨v,⟨generator H Δ lam,hgen⟩⟩,0,fun he => hv (congrArg Subtype.val he)⟩⟩
  let : IsSimpleModule U f.range :=
    FiniteRepresentation.isSimple_of_verma_surjective H Δ lam f.rangeRestrict
      (by rintro ⟨y,x,hx⟩; exact ⟨x,Subtype.ext hx⟩)
  have hk : IsCoatom f.ker :=
    isSimpleModule_iff_isCoatom.mp (IsSimpleModule.congr f.quotKerEquivRange)
  have he : maximalSubmodule H Δ lam = f.ker :=
    (existsUnique_maximal H Δ lam).unique (maximalSubmodule_isCoatom H Δ lam) hk
  let e : V lam ≃ₗ[U] f.range :=
    (Submodule.quotEquivOfEq _ _ he).trans f.quotKerEquivRange
  let i := f.range.subtype.comp e.toLinearMap
  let : IsSemisimpleModule U M := FiniteRepresentation.isSemisimpleModule H Δ
  obtain ⟨p,hp⟩ := IsSemisimpleModule.extension_property i
    (f.range.subtype_injective.comp e.injective) (LinearMap.id (R := U) (M := V lam))
  refine ⟨i,p,hp,?_⟩
  exact hgen

omit [IsAlgClosed K] in
/-- A tensor of two nonzero highest vectors is nonzero and has the sum weight. -/
theorem tensor_highestWeight {lam mu : Wt} {v : M} {w : N}
    (hv : v ≠ 0) (hw : w ≠ 0) (hV : HW lam v) (hW : HW mu w) :
    let := tensorEnvelopingModule (K := K) (L := L) (M := M) (N := N)
    let := tensorEnvelopingModule_isScalarTower (K := K) (L := L) (M := M) (N := N)
    v ⊗ₜ[K] w ≠ 0 ∧ HW (lam+mu) (v ⊗ₜ[K] w) := by
  letI := tensorEnvelopingModule (K := K) (L := L) (M := M) (N := N)
  letI := tensorEnvelopingModule_isScalarTower (K := K) (L := L) (M := M) (N := N)
  refine ⟨?_,?_,?_⟩
  · obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K hv
    let f := (TensorProduct.lid K N).toLinearMap.comp (φ.rTensor N)
    intro hz
    have hh := congrArg f hz
    simp [f,hφ,hw] at hh
  · intro x
    rw [tensorEnvelopingModule_iota_tmul,hV.1 x,hW.1 x,TensorProduct.zero_tmul,
      TensorProduct.tmul_zero,zero_add]
  · intro h
    rw [tensorEnvelopingModule_iota_tmul,hV.2 h,hW.2 h,LinearMap.add_apply,
      add_smul,TensorProduct.smul_tmul',TensorProduct.tmul_smul]

end BGG.Verma
