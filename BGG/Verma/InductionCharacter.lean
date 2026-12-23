import BGG.Verma.TensorInduction
import BGG.Verma.CharacterQuotient
import BGG.Verma.PBW

/-! The balanced induced module of a one-dimensional Lie character is its actual relation quotient. -/
noncomputable section
namespace BGG.CharacterQuotient
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L B : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [LieRing B] [LieAlgebra K B]
local notation "UL" => UniversalEnvelopingAlgebra K L
local notation "UB" => UniversalEnvelopingAlgebra K B
variable (g : B →ₗ⁅K⁆ L) (χ : B →ₗ⁅K⁆ K)

def characterModule : Module UB K := Module.compHom K (character χ).toRingHom

def characterScalarTower :
    letI := characterModule χ
    IsScalarTower K UB K := by
  letI := characterModule χ
  constructor
  intro r a v
  change character χ (r • a) * v = r * (character χ a * v)
  rw [map_smul]
  simp [smul_eq_mul, mul_assoc]

abbrev InducedSpace := by
  letI := characterModule χ
  exact Induction.Space (V:=K) (PBW.envelopingMap g)

def fromInduced : InducedSpace g χ →ₗ[UL] Space g χ := by
  letI := characterModule χ
  letI := characterScalarTower χ
  exact Induction.lift (PBW.envelopingMap g)
    ((relationIdeal (relations g χ)).mkQ.comp
      (TensorProduct.AlgebraTensorModule.rid K UL UL).toLinearMap) (by
    intro a b r
    have he := congrArg (fun v : Space g χ => a • v) (character_smul_generator g χ b)
    have hx : (Submodule.Quotient.mk (a * PBW.envelopingMap g b) : Space g χ) =
        character χ b • (Submodule.Quotient.mk a : Space g χ) := by
      simpa only [generator, RelationQuotient.generator, ← Submodule.Quotient.mk_smul,
        smul_eq_mul, mul_smul_comm, mul_one, smul_comm] using he
    change Submodule.Quotient.mk (r • (a * PBW.envelopingMap g b)) =
      (Submodule.Quotient.mk ((character χ b * r) • a) : Space g χ)
    rw [Submodule.Quotient.mk_smul, hx, Submodule.Quotient.mk_smul, smul_smul, mul_comm])

@[simp] theorem fromInduced_tensor (a : UL) (r : K) :
    letI := characterModule χ
    fromInduced g χ (Induction.tensor (PBW.envelopingMap g) a r) =
      r • (Submodule.Quotient.mk a : Space g χ) := by
  letI := characterModule χ
  rfl

def toInduced : Space g χ →ₗ[UL] InducedSpace g χ := by
  letI := characterModule χ
  letI := characterScalarTower χ
  exact RelationQuotient.universalMapOfScalar (relations g χ)
    (v:=Induction.tensor (PBW.envelopingMap g) 1 (1:K)) (by
    intro x
    have hb := Induction.tensor_balance (PBW.envelopingMap g) 1
      (UniversalEnvelopingAlgebra.ι K x) (1:K)
    change UniversalEnvelopingAlgebra.ι K (g x) •
      Induction.tensor (PBW.envelopingMap g) 1 (1:K) =
      χ x • Induction.tensor (PBW.envelopingMap g) 1 (1:K)
    rw [← PBW.envelopingMap_iota, Induction.smul_tensor, mul_one]
    rw [← one_mul (PBW.envelopingMap g (UniversalEnvelopingAlgebra.ι K x)), hb]
    change Submodule.Quotient.mk (1 ⊗ₜ[K] (character χ (UniversalEnvelopingAlgebra.ι K x) * 1)) =
      χ x • (Submodule.Quotient.mk (1 ⊗ₜ[K] (1:K)) : InducedSpace g χ)
    rw [character_iota, mul_one, ← Submodule.Quotient.mk_smul]
    congr 1
    simpa only [smul_eq_mul, mul_one] using (TensorProduct.tmul_smul (χ x) (1:UL) (1:K)))

@[simp] theorem toInduced_generator :
    letI := characterModule χ
    toInduced g χ (generator g χ) = Induction.tensor (PBW.envelopingMap g) 1 (1:K) := by
  letI := characterModule χ
  exact RelationQuotient.universalMapOfScalar_generator _ _
/-- Scalar coefficients can be pulled out of actual induced tensors. -/
theorem induced_tensor_scalar (a : UL) (r : K) :
    letI := characterModule χ
    Induction.tensor (PBW.envelopingMap g) a r =
      r • Induction.tensor (PBW.envelopingMap g) a (1:K) := by
  letI := characterModule χ
  change Submodule.Quotient.mk (a ⊗ₜ[K] r) =
    r • (Submodule.Quotient.mk (a ⊗ₜ[K] (1:K)) : InducedSpace g χ)
  rw [← Submodule.Quotient.mk_smul]
  congr 1
  simpa only [smul_eq_mul, mul_one] using (TensorProduct.tmul_smul r a (1:K))

/-- The two actual presentations of one-dimensional character induction are equivalent. -/
def inducedEquiv : InducedSpace g χ ≃ₗ[UL] Space g χ := by
  letI := characterModule χ
  letI := characterScalarTower χ
  refine LinearEquiv.ofLinearMap (fromInduced g χ) (toInduced g χ) ?_ ?_
  · apply RelationQuotient.hom_ext
    change fromInduced g χ (toInduced g χ (generator g χ)) = generator g χ
    rw [toInduced_generator, fromInduced_tensor]
    simp [generator, RelationQuotient.generator]
  · apply Induction.hom_ext
    intro r
    change toInduced g χ (fromInduced g χ (Induction.tensor (PBW.envelopingMap g) 1 r)) =
      Induction.tensor (PBW.envelopingMap g) 1 r
    rw [fromInduced_tensor]
    change (toInduced g χ).restrictScalars K (r • generator g χ) = _
    rw [LinearMap.map_smul]
    change r • toInduced g χ (generator g χ) = _
    rw [toInduced_generator]
    exact (induced_tensor_scalar g χ 1 r).symm
end BGG.CharacterQuotient

namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Actual Borel induction of its one-dimensional highest-weight character is the Verma module. -/
def inducedBorelEquiv (μ : H →ₗ[K] K) :
    CharacterQuotient.InducedSpace (bPos H Δ).incl (borelCharacter H Δ μ) ≃ₗ[UniversalEnvelopingAlgebra K L]
      Space H Δ μ :=
  (CharacterQuotient.inducedEquiv (bPos H Δ).incl (borelCharacter H Δ μ)).trans
    (borelQuotientEquiv H Δ μ).symm
/-- The comparison preserves the actual highest-weight generator. -/
@[simp] theorem inducedBorelEquiv_generator (μ : H →ₗ[K] K) :
    letI := CharacterQuotient.characterModule (borelCharacter H Δ μ)
    inducedBorelEquiv H Δ μ
      (Induction.tensor (PBW.envelopingMap (bPos H Δ).incl) 1 (1:K)) = generator H Δ μ := by
  letI := CharacterQuotient.characterModule (borelCharacter H Δ μ)
  change fromBorelQuotient H Δ μ
    (CharacterQuotient.fromInduced (bPos H Δ).incl (borelCharacter H Δ μ)
      (Induction.tensor (PBW.envelopingMap (bPos H Δ).incl) 1 (1:K))) = _
  rw [CharacterQuotient.fromInduced_tensor, one_smul]
  exact fromBorelQuotient_generator H Δ μ
end BGG.Verma
