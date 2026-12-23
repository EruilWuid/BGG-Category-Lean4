import BGG.Jantzen.DeformationFormReduction
import BGG.Jantzen.SmithFiltration

/-! The actual residue field and tensor reduction of the local deformation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular IsLocalRing
open scoped TensorProduct
variable (K : Type*) [Field K]

instance localEval_isLocalHom : IsLocalHom (localEval K).toRingHom :=
  IsLocalHom.of_surjective _ (localEval_surjective K)

/-- Evaluation descends to the actual residue field as a K-algebra map. -/
def residueEvaluation : ResidueField (LocalRing K) →ₐ[K] K where
  __ := ResidueField.lift (localEval K).toRingHom
  commutes' a := by
    change localEval K (algebraMap K (LocalRing K) a) = a
    exact (localEval K).commutes a

/-- The actual residue field is K, by the evaluated quotient map. -/
def residueEquiv : ResidueField (LocalRing K) ≃ₐ[K] K :=
  AlgEquiv.ofBijective (residueEvaluation K) ⟨(residueEvaluation K).injective, by
    intro a
    exact ⟨residue (LocalRing K) (algebraMap K (LocalRing K) a), (localEval K).commutes a⟩⟩

@[simp] theorem residueEquiv_residue (a : LocalRing K) :
    residueEquiv K (residue (LocalRing K) a) = localEval K a := rfl

variable {K} {L : Type*} [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)
local notation "R" => LocalRing K
local notation "κ" => ResidueField R

/-- The actual evaluation respects the local coefficients through their residue evaluation. -/
theorem localEvaluate_smul (r : R) (x : LocalSpace H Δ μ) :
    localEvaluate H Δ μ (r • x) = localEval K r • localEvaluate H Δ μ x := by
  induction x using CoefficientInduction.tensor_induction with
  | hz => simp
  | ha x y hx hy => simp only [smul_add, map_add, hx, hy]
  | ht u a =>
    change localEvaluate H Δ μ (r • tensor H Δ μ (localParameter K) u a) = _
    rw [tensor, CoefficientInduction.smul_tensor]
    change localEvaluate H Δ μ (tensor H Δ μ (localParameter K) u (r * a)) = _
    rw [localEvaluate_tensor]
    change _ = localEval K r • localEvaluate H Δ μ (tensor H Δ μ (localParameter K) u a)
    rw [localEvaluate_tensor, map_mul, mul_smul]

/-- The true specialization is a semilinear map for the coefficient evaluation. -/
def localEvaluateSemilinear : LocalSpace H Δ μ →ₛₗ[(localEval K).toRingHom] Verma.Space H Δ μ where
  toFun := localEvaluate H Δ μ
  map_add' := (localEvaluate H Δ μ).map_add
  map_smul' := localEvaluate_smul H Δ μ

/-- Each actual PBW vector specializes to the corresponding original PBW vector. -/
@[simp] theorem localEvaluate_monomial (w : PBW.OrderedWord (finrank K (nNeg H Δ))) :
    localEvaluate H Δ μ (monomialBasis H Δ μ (localParameter K) w) = Verma.monomialBasis H Δ μ w := by
  rw [monomialBasis_apply, map_smul, generator, localEvaluate_tensor, map_one, one_smul,
    one_smul, Verma.monomialBasis_apply]

/-- PBW bases and the proved residue-field identification give an actual tensor-reduction equivalence. -/
def residueTensorEquiv : (κ ⊗[R] LocalSpace H Δ μ) ≃ₗ[K] Verma.Space H Δ μ :=
  (((monomialBasis H Δ μ (localParameter K)).baseChange κ).repr.restrictScalars K).trans
    ((Finsupp.mapRange.linearEquiv (residueEquiv K).toLinearEquiv).trans
      (Verma.monomialBasis H Δ μ).repr.symm)


/-- Actual specialization evaluates every PBW coordinate. -/
theorem localEvaluate_coordinates (x : LocalSpace H Δ μ) :
    (Verma.monomialBasis H Δ μ).repr (localEvaluate H Δ μ x) =
      Finsupp.mapRange (localEval K) (map_zero _) ((monomialBasis H Δ μ (localParameter K)).repr x) := by
  have he : (Verma.monomialBasis H Δ μ).repr.toLinearMap.comp (localEvaluateSemilinear H Δ μ) =
      (Finsupp.mapRange.linearMap (localEval K).toRingHom.toSemilinearMap).comp
        (monomialBasis H Δ μ (localParameter K)).repr.toLinearMap := by
    apply (monomialBasis H Δ μ (localParameter K)).ext
    intro w
    change (Verma.monomialBasis H Δ μ).repr (localEvaluate H Δ μ
      (monomialBasis H Δ μ (localParameter K) w)) = _
    rw [localEvaluate_monomial, Basis.repr_self]
    simp
  exact LinearMap.congr_fun he x

/-- The tensor comparison really commutes with the actual reduction and the actual quotient evaluation. -/
@[simp] theorem residueTensorEquiv_reduce (x : LocalSpace H Δ μ) :
    residueTensorEquiv H Δ μ (BGG.Jantzen.reduce x) = localEvaluate H Δ μ x := by
  apply (Verma.monomialBasis H Δ μ).repr.injective
  simp only [residueTensorEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [localEvaluate_coordinates]
  ext w
  simp [BGG.Jantzen.reduce, Basis.baseChange_repr_tmul, Algebra.smul_def,
    ResidueField.algebraMap_eq]

end BGG.Jantzen.Deformation


