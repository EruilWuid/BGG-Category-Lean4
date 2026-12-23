import BGG.Verma.BottWeightedCohomology
import BGG.Enveloping.TrivialHomCartan

/-! The usual Cartan action on ordinary negative cochains with the dual simple coefficients. -/

noncomputable section

namespace BGG.Verma.BottNegativeCochainCartan

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular CEAugmentation
open scoped ModuleCat.Algebra TensorProduct
attribute [local instance] CEAugmentation.freeTrivialModule
  CENegativeCartan.envelopingLieRing CENegativeCartan.envelopingLieModule
  CENegativeCartan.nilradicalLieRing CENegativeCartan.nilradicalLieModule
attribute [-instance] ModuleCat.Hom.instModule ModuleCat.instSMulHom

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K)

local notation "V" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "X" => (Functor.obj (BottNegativeResolution.restrictNegative H Δ)
  (ObjectProperty.FullSubcategory.obj (BottNegativeWeights.endpoint H Δ lam)) : ModuleCat V)
local notation "T" => ModuleCat.of V K
local notation "D" => EnvelopingTensorCohomology.Coefficient (K := K) (L := nNeg H Δ) X
local notation "Q" => BottWeightedComparison.tensorResolution H Δ lam
local notation "qw" => BottWeightedComparison.tensorWeights H Δ lam
local notation "xw" => BottNegativeWeights.objectWeights H Δ (BottNegativeWeights.endpoint H Δ lam)
local notation "C" => freeChainComplex (K := K) (L := nNeg H Δ)
local notation "coeq" => EnvelopingTensorCochains.cochainEquiv (K := K) (L := nNeg H Δ) X
local notation "trivial" => EnvelopingTrivialHom.iota_trivial (K := K) (L := nNeg H Δ)
local notation "Co" n => ((⋀[K]^n (nNeg H Δ)) →ₗ[K] D)

set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

/-- The actual Cartan operator on a homogeneous cochain of the tensored resolution. -/
def homOperator (n : ℕ) (h : H) : Module.End K ((Q).complex.X n ⟶ T) :=
  EnvelopingTrivialHom.operator ((qw).term n) (trivial) h

/-- In ordinary CE cochain coordinates the operator is induced by the diagonal Cartan action. -/
def operator (n : ℕ) (h : H) : Module.End K (Co n) :=
  ((coeq) n).toLinearMap.comp ((homOperator H Δ lam n h).comp ((coeq) n).symm.toLinearMap)

theorem operator_apply_equiv (n : ℕ) (h : H) (f : (Q).complex.X n ⟶ T) :
    operator H Δ lam n h ((coeq) n f) = (coeq) n (homOperator H Δ lam n h f) := by
  change (coeq) n (homOperator H Δ lam n h (((coeq) n).symm ((coeq) n f))) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem equiv_d (n : ℕ) (f : (Q).complex.X n ⟶ T) :
    (coeq) (n+1) ((Q).complex.d (n+1) n ≫ f) =
      CEFreeCochains.differential n ((coeq) n f) :=
  EnvelopingTensorCochains.cochainEquiv_d (K := K) (L := nNeg H Δ) X n f

/-- The ordinary CE differential commutes with the Cartan operator. -/
theorem differential_operator (n : ℕ) (h : H) (f : Co n) :
    CEFreeCochains.differential n (operator H Δ lam n h f) =
      operator H Δ lam (n+1) h (CEFreeCochains.differential n f) := by
  obtain ⟨g,rfl⟩ := ((coeq) n).surjective f
  rw [operator_apply_equiv, ← equiv_d H Δ lam, ← equiv_d H Δ lam, operator_apply_equiv]
  exact congrArg ((coeq) (n+1))
    (EnvelopingTrivialHom.natural ((qw).term (n+1)) ((qw).term n) ((Q).complex.d (n+1) n)
      ((qw).differential (n+1) n) (trivial) h g).symm

/-- At coefficient evaluation, the ordinary operator is minus the action on the input coefficient
and minus the action on the exterior argument. -/
theorem operator_eval (n : ℕ) (h : H) (f : Co n) (w : ⋀[K]^n (nNeg H Δ)) (x : X) :
    letI := (xw).lieRing
    EnvelopingTensorCohomology.coefficientEquivDual (K := K) (L := nNeg H Δ) X
        (operator H Δ lam n h f w) x =
      -EnvelopingTensorCohomology.coefficientEquivDual (K := K) (L := nNeg H Δ) X (f w) ⁅h,x⁆ -
        EnvelopingTensorCohomology.coefficientEquivDual (K := K) (L := nNeg H Δ) X
          (f (ExteriorPowerAction.induced n (CENegativeCartan.nilradicalOperator H Δ h) w)) x := by
  letI := (xw).lieRing
  letI := (CENegativeCartan.freeTermWeights H Δ n).lieRing
  letI := ((qw).term n).lieRing
  obtain ⟨g,rfl⟩ := ((coeq) n).surjective f
  rw [operator_apply_equiv]
  rw [EnvelopingTensorCochains.eval, EnvelopingTensorCochains.eval, EnvelopingTensorCochains.eval]
  change (EnvelopingTrivialHom.onMorphism ((qw).term n) (trivial) h g).hom _ = _
  rw [EnvelopingTrivialHom.onMorphism_apply]
  rw [EnvelopingTensorWeights.lie_tensorPure (xw) (CENegativeCartan.freeTermWeights H Δ n), map_add, neg_add]
  have he : ⁅h, ((1 : V) ⊗ₜ[K] w : (C).X n)⁆ =
      ((1 : V) ⊗ₜ[K] ExteriorPowerAction.induced n (CENegativeCartan.nilradicalOperator H Δ h) w : (C).X n) := by
    change (LieModule.toEnd K H (V ⊗[K] (⋀[K]^n (nNeg H Δ))) h) ((1 : V) ⊗ₜ[K] w) = _
    rw [← CENegativeCartan.operator_eq_lie]
    simp [CENegativeCartan.operator, Enveloping.NegativeCartan.operator_one]
  rw [he]
  simp only [sub_eq_add_neg] <;> rfl

end BGG.Verma.BottNegativeCochainCartan

attribute [instance] ModuleCat.Hom.instModule ModuleCat.instSMulHom
