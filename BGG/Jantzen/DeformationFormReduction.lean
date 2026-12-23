import BGG.Jantzen.DeformationForm

/-! Reduction of the actual local deformation form to the existing Verma form. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling MulOpposite BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)
local notation "U" => UniversalEnvelopingAlgebra K L

/-- Local evaluation of the Cartan character is the original weight evaluation. -/
theorem localEval_cartanEvaluation :
    (localEval K).comp (cartanEvaluation H Δ μ (localParameter K)) = Center.cartanEvaluation H Δ μ := by
  apply UniversalEnvelopingAlgebra.hom_ext
  ext h
  simp only [LieHom.comp_apply,AlgHom.toLieHom_apply,AlgHom.comp_apply,cartanEvaluation_iota,
    weight_apply,map_add,map_mul,AlgHom.commutes,localEval_parameter,zero_mul,add_zero,
    Center.cartanEvaluation_iota]
  rfl

/-- Evaluation on a pure induced tensor is its actual scalar coefficient times a Verma vector. -/
theorem localEvaluate_tensor (u : U) (a : LocalRing K) :
    localEvaluate H Δ μ (tensor H Δ μ (localParameter K) u a) =
      localEval K a • (u • Verma.generator H Δ μ) := by
  letI := CharacterQuotient.characterModule (Verma.borelCharacter H Δ μ)
  change Verma.fromBorelQuotient H Δ μ
    (CharacterQuotient.fromInduced (bPos H Δ).incl (Verma.borelCharacter H Δ μ)
      (Induction.tensor (PBW.envelopingMap (bPos H Δ).incl) u (localEval K a))) = _
  rw [CharacterQuotient.fromInduced_tensor]
  have hu : (Submodule.Quotient.mk u : Verma.BorelQuotient H Δ μ) =
      u • CharacterQuotient.generator (bPos H Δ).incl (Verma.borelCharacter H Δ μ) := by
    change Submodule.Quotient.mk u = Submodule.Quotient.mk (u*1)
    rw [mul_one]
  rw [hu]
  change (Verma.fromBorelQuotient H Δ μ).restrictScalars K (localEval K a • _) = _
  rw [map_smul]
  change _ • Verma.fromBorelQuotient H Δ μ (u • _) = _
  rw [map_smul, Verma.fromBorelQuotient_generator]

/-- The existing scalar form has the same universal recipe on actual generated vectors. -/
theorem originalForm_action_generator (u v : U) :
    Verma.shapovalovBilin H Δ μ (u • Verma.generator H Δ μ) (v • Verma.generator H Δ μ) =
      Center.cartanEvaluation H Δ μ (Shapovalov.universalPairing H Δ u v) := by
  change Shapovalov.scalarPairing H Δ μ (u*1) (v*1) = _
  simp only [mul_one, Shapovalov.scalarPairing_apply]

/-- Reduction of the constructed form is exactly the existing normalized Verma form. -/
theorem form_reduction (x y : LocalSpace H Δ μ) :
    localEval K (form H Δ μ (localParameter K) x y) =
      Verma.shapovalovBilin H Δ μ (localEvaluate H Δ μ x) (localEvaluate H Δ μ y) := by
  induction x using CoefficientInduction.tensor_induction
    (PBW.envelopingMap (bPos H Δ).incl) (character H Δ μ (localParameter K)) with
  | hz => simp only [map_zero,LinearMap.zero_apply]
  | ha x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz]
  | ht u a =>
    induction y using CoefficientInduction.tensor_induction
      (PBW.envelopingMap (bPos H Δ).incl) (character H Δ μ (localParameter K)) with
    | hz => simp only [map_zero]
    | ha y z hy hz => simp only [map_add,hy,hz]
    | ht v c =>
      change localEval K (form H Δ μ (localParameter K)
        (tensor H Δ μ (localParameter K) u a) (tensor H Δ μ (localParameter K) v c)) =
        Verma.shapovalovBilin H Δ μ
          (localEvaluate H Δ μ (tensor H Δ μ (localParameter K) u a))
          (localEvaluate H Δ μ (tensor H Δ μ (localParameter K) v c))
      rw [form_tensor, localEvaluate_tensor,localEvaluate_tensor]
      simp only [map_mul,map_smul,LinearMap.smul_apply,smul_eq_mul,originalForm_action_generator]
      have he := DFunLike.congr_fun (localEval_cartanEvaluation H Δ μ)
        (Shapovalov.universalPairing H Δ u v)
      change localEval K (cartanEvaluation H Δ μ (localParameter K)
        (Shapovalov.universalPairing H Δ u v)) = _ at he
      rw [he]
      ring

end BGG.Jantzen.Deformation
