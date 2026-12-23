import BGG.Verma.BottPositiveCohomology
import BGG.Verma.FiniteSimpleOrdinaryDual
import BGG.Weight.LongestWeylRho

/-! Humphreys §6.6 in the negative nilradical convention, with the original
simple as coefficient object. Ordinary duality changes the label by -w₀. -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma.BottNegativeSimple
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "N" => nNeg H Δ
local notation "V" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "inc" => PBW.envelopingMap (LieSubalgebra.incl (nNeg H Δ))
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "S" => SimpleQuotient H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- Restriction along an algebra homomorphism preserves the underlying field vector space. -/
def scalarEquiv {A B : Type u} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    (a : A →ₐ[K] B) (M : Type u) [AddCommGroup M] [Module K M] [Module B M] [IsScalarTower K B M] :
    (ModuleCat.restrictScalars a.toRingHom).obj (ModuleCat.of B M) ≃ₗ[K] M where
  toFun m := m
  invFun m := m
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r m := by
    let m' : M := m
    change @SMul.smul B M _ (a (algebraMap K A r)) m' = @SMul.smul K M _ r m'
    rw [a.commutes]
    exact algebraMap_smul B r m'


def simple (lam : H →ₗ[K] K) : ModuleCat.{u} V :=
  (BottNegativeResolution.restrictNegative H Δ).obj (ModuleCat.of U (S lam))

abbrev cohomology (lam : H →ₗ[K] K) (n : ℕ) :=
  CEFreeCohomology.Cohomology (K:=K) (L:=N) (M:=simple H Δ lam) n

variable (lam : H →ₗ[K] K) (hl : DominantIntegral H Δ lam)
local notation "X" => simple H Δ lam
local notation "D" => EnvelopingTensorCohomology.Coefficient (K:=K) (L:=nNeg H Δ) (simple H Δ lam)
local notation "μ" => -((RootWords.longest (rootSystem H) Δ) • lam)
local notation "Y" => simple H Δ (μ)

attribute [-instance] LinearMap.instSMul LinearMap.instDistribMulAction
attribute [local instance] Contragredient.envelopingModule Contragredient.tower Contragredient.comm

include hl in
theorem dominant_dual : DominantIntegral H Δ (μ) := by
  let := simpleQuotient_finite_of_dominantIntegral H Δ lam hl
  obtain ⟨e⟩ := FiniteSimpleOrdinaryDual.dual_equiv_simple H Δ lam hl
  let : Module.Finite K (S (μ)) := Module.Finite.of_surjective (e.restrictScalars K).toLinearMap e.surjective
  exact dominantIntegral_of_simpleQuotient_finite H Δ (μ)

def dualEquiv : D ≃ₗ[K] Module.Dual K (S lam) :=
  (EnvelopingTensorCohomology.coefficientEquivDual X).trans
    (LinearEquiv.arrowCongr (scalarEquiv (inc) (S lam)) (LinearEquiv.refl K K))

def comparison : D ≃ₗ[K] Y :=
  (dualEquiv H Δ lam).trans
    (((FiniteSimpleOrdinaryDual.dual_equiv_simple H Δ lam hl).some.restrictScalars K).trans
      (scalarEquiv (inc) (S (μ))).symm)

theorem comparison_iota (x : N) (f : D) :
    comparison H Δ lam hl (UniversalEnvelopingAlgebra.ι K x • f) =
      UniversalEnvelopingAlgebra.ι K x • comparison H Δ lam hl f := by
  let e := (FiniteSimpleOrdinaryDual.dual_equiv_simple H Δ lam hl).some
  let c := UniversalEnvelopingAlgebra.ι K x
  change e (dualEquiv H Δ lam (c • f)) = inc c • e (dualEquiv H Δ lam f)
  rw [← map_smul]
  apply congrArg e
  apply LinearMap.ext
  intro v
  have h := EnvelopingTensorCohomology.coefficientEquivDual_iota X x f
    ((scalarEquiv (inc) (S lam)).symm v)
  change dualEquiv H Δ lam (c • f) v = -dualEquiv H Δ lam f (inc c • v) at h
  rw [h,show inc c = UniversalEnvelopingAlgebra.ι K (x:L) from PBW.envelopingMap_iota _ _,
    Contragredient.iota_apply]

theorem comparison_smul (b : V) (f : D) :
    comparison H Δ lam hl (b • f) = b • comparison H Δ lam hl f := by
  induction b using BGG.enveloping_induction generalizing f with
  | hscalar r => simp only [algebraMap_smul,map_smul]
  | hlie x => exact comparison_iota H Δ lam hl x f
  | hadd a b ha hb => simp only [add_smul,map_add,ha,hb]
  | hmul a b ha hb => simp only [mul_smul,ha,hb]

def cohomologyEquiv (n : ℕ) :
    EnvelopingTensorCohomology.DualCohomology (K:=K) (L:=N) X n ≃ₗ[K]
      cohomology H Δ (μ) n := by
  let j : N ≃ₗ⁅K⁆ N := LieEquiv.refl
  have he : PBW.envelopingMap j.toLieHom = AlgHom.id K V := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change PBW.envelopingMap j.toLieHom (UniversalEnvelopingAlgebra.ι K x) = UniversalEnvelopingAlgebra.ι K x
    exact PBW.envelopingMap_iota _ _
  apply CEFreeCohomologyTransport.cohomologyEquiv j (comparison H Δ lam hl)
  · intro a x
    rw [he,AlgHom.id_apply,comparison_smul]
  · intro a y
    change (comparison H Δ lam hl).symm (PBW.envelopingMap j.toLieHom a • y) = _
    apply (comparison H Δ lam hl).injective
    rw [LinearEquiv.apply_symm_apply,he,AlgHom.id_apply,comparison_smul,LinearEquiv.apply_symm_apply]

include hl in
theorem bott (n : ℕ) : finrank K (cohomology H Δ lam n) =
    Nat.card (WeakBGGCanonicalBiproduct.Layer H Δ n) := by
  have h := (cohomologyEquiv H Δ (μ) (dominant_dual H Δ lam hl) n).finrank_eq.symm.trans
    (BottNegativeCohomology.finrank_eq_card_layer H Δ (μ) (dominant_dual H Δ lam hl) n)
  have he : -((w₀) • (μ)) = lam := by
    rw [smul_neg,neg_neg]
    simpa only [RootWords.longest_inv] using inv_smul_smul (w₀) lam
  rw [he] at h
  exact h

end BGG.Verma.BottNegativeSimple
