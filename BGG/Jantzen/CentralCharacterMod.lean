import BGG.Jantzen.DeformationCentralCharacter

/-! A proved HC-character equation for actual highest vectors modulo a stable
coefficient submodule. This is later applied to the parameter-square submodule. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L A N : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [CommRing A] [Algebra K A] (μ : H →ₗ[K] K) (t : A)
  [AddCommGroup N] [Module K N] [Module A N]
  [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K A N] [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) A N]
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "UB" => UniversalEnvelopingAlgebra K (bPos H Δ)

/-- Evaluate an unbalanced induced tensor on a specified vector. -/
def highestTensorEvaluation (v : N) : U ⊗[K] A →ₗ[K] N :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun a => a • (u • v)
          map_add' := fun a b => add_smul a b _
          map_smul' := fun k a => smul_assoc k a (u • v) }
      map_add' := fun u w => by
        ext a
        change a • ((u+w) • v) = a • (u • v) + a • (w • v)
        rw [add_smul, smul_add]
      map_smul' := fun k u => by
        ext a
        change a • ((k • u) • v) = k • (a • (u • v))
        rw [smul_assoc, smul_comm a k] }

@[simp] theorem highestTensorEvaluation_tmul (v : N) (u : U) (a : A) :
    highestTensorEvaluation v (u ⊗ₜ[K] a) = a • (u • v) := rfl

/-- Actual Borel-generator relations modulo a stable submodule extend to its enveloping algebra. -/
theorem borel_relation_mod (S : Submodule A N)
    (hS : ∀ u : U, ∀ x ∈ S, u • x ∈ S) (v : N)
    (hv : ∀ b : bPos H Δ,
      UniversalEnvelopingAlgebra.ι K (b : L) • v - borelCharacter H Δ μ t b • v ∈ S)
    (b : UB) :
    PBW.envelopingMap (bPos H Δ).incl b • v - character H Δ μ t b • v ∈ S := by
  induction b using BGG.enveloping_induction with
  | hscalar k => simp only [AlgHom.commutes, algebraMap_smul, sub_self]; exact S.zero_mem
  | hlie b => simpa only [PBW.envelopingMap_iota, character,
      UniversalEnvelopingAlgebra.lift_ι_apply, LieSubalgebra.coe_incl] using hv b
  | hadd b c hb hc =>
      simpa only [map_add, add_smul, add_sub_add_comm] using S.add_mem hb hc
  | hmul b c hb hc =>
      have hh := S.add_mem (hS (PBW.envelopingMap (bPos H Δ).incl b) _ hc)
        (S.smul_mem (character H Δ μ t c) hb)
      convert hh using 1
      simp only [map_mul, mul_smul, smul_sub]
      rw [smul_comm (PBW.envelopingMap (bPos H Δ).incl b) (character H Δ μ t c) v,
        smul_comm (character H Δ μ t b) (character H Δ μ t c) v]
      abel

/-- HC evaluation on a highest vector modulo a coefficient submodule follows from
actual balanced induction; no central-action formula is assumed. -/
theorem central_relation_mod (S : Submodule A N)
    (hS : ∀ u : U, ∀ x ∈ S, u • x ∈ S) (v : N)
    (hv : ∀ b : bPos H Δ,
      UniversalEnvelopingAlgebra.ι K (b : L) • v - borelCharacter H Δ μ t b • v ∈ S)
    (z : Subalgebra.center K U) :
    z.val • v - cartanEvaluation H Δ μ t (Center.harishChandraProjection H Δ z.val) • v ∈ S := by
  letI := CoefficientInduction.coefficientModule (character H Δ μ t)
  letI := CoefficientInduction.coefficientScalarTower (character H Δ μ t)
  let p := ((S.restrictScalars K).mkQ).comp (highestTensorEvaluation (K:=K) (L:=L) (A:=A) v)
  have hp (u : U) (b : UB) (a : A) :
      p ((u * PBW.envelopingMap (bPos H Δ).incl b) ⊗ₜ[K] a) =
        p (u ⊗ₜ[K] (b • a)) := by
    change Submodule.Quotient.mk (a • ((u * PBW.envelopingMap (bPos H Δ).incl b) • v)) =
      Submodule.Quotient.mk ((character H Δ μ t b * a) • (u • v))
    rw [Submodule.Quotient.eq]
    change _ ∈ S
    have hh := S.smul_mem a (hS u _ (borel_relation_mod H Δ μ t S hS v hv b))
    convert hh using 1
    simp only [mul_smul, smul_sub]
    rw [smul_comm u (character H Δ μ t b) v,
      smul_comm (character H Δ μ t b) a (u • v)]
  let F := Induction.linearDesc (PBW.envelopingMap (bPos H Δ).incl) p hp
  have hz := central_smul_generator H Δ μ t z
  rw [generator, tensor, CoefficientInduction.enveloping_smul_tensor, mul_one,
    CoefficientInduction.smul_tensor, mul_one] at hz
  have he := congrArg F hz
  simp only [F, CoefficientInduction.tensor, Induction.linearDesc_tensor, p,
    LinearMap.comp_apply, highestTensorEvaluation_tmul, one_smul] at he
  exact (Submodule.Quotient.eq (S.restrictScalars K)).mp he

end BGG.Jantzen.Deformation




