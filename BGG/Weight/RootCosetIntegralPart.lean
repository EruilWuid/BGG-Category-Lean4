import BGG.Weight.RootCosetSubsystemLift

/-! The canonical integral-root part of an arbitrary Cartan weight. -/

noncomputable section

namespace BGG.Weight.RootCosetIntegralPart

open Module LieAlgebra.IsKilling BGG.Verma.FiniteSimpleRationalNorm
open scoped Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat
  Verma.FiniteSimpleRationalNorm.cartanRat

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (ξ : H →ₗ[K] K)

local notation "P" => integralRootSystem H ξ
local notation "S" => RootPairing.rootSpan (integralRootPairing H ξ) K
local notation "T" => RootPairing.corootSpan (integralRootPairing H ξ) K
local notation "Sℚ" => RootPairing.rootSpan (integralRootPairing H ξ) ℚ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance perfectSubsystem : (P).toLinearMap.IsPerfPair :=
  (P).isPerfPair_toLinearMap

/-- Restrict a weight to the subsystem coroot space and use its perfect pairing
to realize the result as a vector in the subsystem root span. -/
def project : (H →ₗ[K] K) →ₗ[K] S := by
  let evaluate : (H →ₗ[K] K) →ₗ[K] Module.Dual K T :=
    { toFun := fun x => x.comp (T).subtype
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro h
        rfl
      map_smul' := by
        intro a x
        apply LinearMap.ext
        intro h
        rfl }
  exact (P).toLinearMap.toPerfPair.symm.toLinearMap.comp evaluate

/-- The perfect subsystem pairing evaluates through the actual ambient coroot. -/
theorem pair_coroot (x : S) (i : {a : H.root // IntegralRoot H ξ a}) :
    (P).toLinearMap x ((P).coroot i) = x.val ((rootSystem H).coroot i.val) := by
  have h := (integralRootPairing H ξ).restrictScalars_toLinearMap_apply_apply K x ((P).coroot i)
  change algebraMap K K ((P).toLinearMap x ((P).coroot i)) =
    x.val ((rootSystem H).coroot i.val) at h
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using h

/-- Projection preserves every integral coroot evaluation. -/
theorem project_coroot (x : H →ₗ[K] K) (i : {a : H.root // IntegralRoot H ξ a}) :
    (project H ξ x).val ((rootSystem H).coroot i.val) = x ((rootSystem H).coroot i.val) := by
  rw [← pair_coroot]
  exact DFunLike.congr_fun ((P).toLinearMap.toPerfPair.apply_symm_apply (x.comp (T).subtype)) ((P).coroot i)

/-- The indicated coroot values uniquely determine a vector in the subsystem root span. -/
theorem eq_of_coroots (Δ : (rootSystem H).Base) (x y : S)
    (he : ∀ i : {a : H.root // IntegralRoot H ξ a},
      x.val ((rootSystem H).coroot i.val) = y.val ((rootSystem H).coroot i.val)) : x = y := by
  apply (P).toLinearMap.toPerfPair.injective
  apply (integralRootBase H Δ ξ).toCoweightBasis.ext
  intro i
  change (P).toLinearMap x ((integralRootBase H Δ ξ).toCoweightBasis i) =
    (P).toLinearMap y ((integralRootBase H Δ ξ).toCoweightBasis i)
  rw [RootPairing.Base.toCoweightBasis_apply,pair_coroot,pair_coroot]
  exact he i

/-- The difference between a weight and its integral-root part is fixed by the
original root-coset stabilizer. -/
theorem remainder_fixed (x : H →ₗ[K] K) (g : rootCosetStabilizer H ξ) :
    g.val • (x-(project H ξ x).val) = x-(project H ξ x).val := by
  rcases g with ⟨g,hg⟩
  have hi := rootCosetStabilizer_le_integralReflectionGroup H ξ hg
  let v := x-(project H ξ x).val
  change g • v = v
  clear hg
  induction hi using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    rw [RootPairing.Equiv.reflection_smul,RootPairing.reflection_apply]
    have hz : (rootSystem H).coroot' i.val v = 0 := by
      change x ((rootSystem H).coroot i.val) - (project H ξ x).val ((rootSystem H).coroot i.val) = 0
      rw [project_coroot,sub_self]
    rw [hz,zero_smul,sub_zero]
  | one => exact one_smul _ _
  | mul a b _ _ ha hb => rw [mul_smul,hb,ha]
  | inv a _ ha =>
    calc
      a⁻¹ • v = a⁻¹ • (a • v) := congrArg (fun q : H →ₗ[K] K => a⁻¹ • q) ha.symm
      _ = v := inv_smul_smul _ _

/-- The actual displacement is reproduced by the canonical integral-root part. -/
theorem displacement (x : H →ₗ[K] K) (g : rootCosetStabilizer H ξ) :
    g.val • x - x = g.val • (project H ξ x).val - (project H ξ x).val := by
  have h := remainder_fixed H ξ x g
  rw [smul_sub] at h
  calc
    g.val • x - x =
        (g.val • x - g.val • (project H ξ x).val) - (x-(project H ξ x).val) +
          (g.val • (project H ξ x).val - (project H ξ x).val) := by abel
    _ = _ := by rw [h,sub_self,zero_add]

/-- At the defining weight the canonical integral-root part lies in the rational
span of the integral roots. -/
theorem project_mem_rational (Δ : (rootSystem H).Base) :
    (project H ξ ξ).val ∈ Sℚ := by
  obtain ⟨a,ha⟩ := RootCosetRationalPart.exists_rationalPart H ξ
  obtain ⟨b,hb⟩ := RootCosetSubsystemLift.exists_subsystem_part H ξ a
  have hS : Sℚ ≤ (S).restrictScalars ℚ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (integralRootPairing H ξ).rootSpanMem K i |>.property
  let c : S := ⟨b.val,hS b.property⟩
  have he : project H ξ ξ = c := eq_of_coroots H ξ Δ _ _ (fun i => by
    rw [project_coroot]
    exact RootCosetRationalPart.coroot_eq_of_displacements H ξ b.val
      (fun g => (ha g).trans (hb g)) i.val i.property)
  rw [he]
  exact b.property

end BGG.Weight.RootCosetIntegralPart