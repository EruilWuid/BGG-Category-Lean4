import BGG.CategoryO.HighestWeightDualityExtensions
import BGG.Jantzen.CentralSelfAdjoint
import BGG.Center.VermaCharacter

/-! The full enveloping action on restricted functionals, specialized to central scalars. -/
noncomputable section
namespace BGG.CategoryODuality
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "hτ" => Chevalley.rootAntiInvolution_cartan H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
open MulOpposite
local notation "D" => obj H Δ (τ) (hτ)
variable (X : CategoryO.{u,u,u} K L H (nPos H Δ))

theorem restricted_smul_apply (a : U) (v : (D X).obj) (x : X.obj) :
    (a • v).val x = v.val (unop ((τ).envelopingHom a) • x) := by
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=X.obj)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=X.obj)
  let := (τ).dualLieRingModule (M := X.obj)
  let := (τ).dualLieModule (M := X.obj)
  let W := (τ).weightDualSubmodule (M := X.obj) H (adjoint_weightSemisimple H)
  let := (τ).weightDualEnvelopingModule (M := X.obj) H (adjoint_weightSemisimple H)
  let := envelopingModule_isScalarTower (LieModule.toEnd K L W)
  change W at v
  have hu : ∀ a : U, ∀ v : W, ∀ x : X.obj,
      (a • v).val x = v.val (unop ((τ).envelopingHom a) • x) := by
    intro b
    apply enveloping_induction (C := fun a => ∀ v : W, ∀ x : X.obj,
      (a • v).val x = v.val (unop ((τ).envelopingHom a) • x))
    · intro c ψ y
      rw [algebraMap_smul,AlgHom.commutes]
      change c • ψ.val y = ψ.val (algebraMap K U c • y)
      rw [algebraMap_smul,map_smul]
    · intro l ψ y
      rw [LieAntiInvolution.envelopingHom_ι,unop_op]
      change ((envelopingModule (LieModule.toEnd K L W)).smul (UniversalEnvelopingAlgebra.ι K l) ψ).val y = _
      rw [envelopingModule_ι_smul]
      exact (τ).dual_lie_apply l ψ.val y
    · intro b c hb hc ψ y
      rw [mul_smul,hb,hc,map_mul,unop_mul,mul_smul]
    · intro b c hb hc ψ y
      rw [add_smul,map_add,MulOpposite.unop_add,add_smul,map_add]
      exact congrArg₂ (· + ·) (hb ψ y) (hc ψ y)
  exact hu a v x

/-- If the center acts scalarly on X, the same scalar acts on the restricted dual. -/
theorem central_scalar_dual (z : Subalgebra.center K U) (c : K)
    (hc : ∀ x : X.obj, z.val • x = c • x) (v : (D X).obj) :
    z.val • v = c • v := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rw [restricted_smul_apply,CoefficientEnveloping.rootTranspose_center_fixed H Δ z,hc,map_smul]
  change _ = (algebraMap K U c • v).val x
  rw [restricted_smul_apply,AlgHom.commutes]
  change _ = v.val (algebraMap K U c • x)
  rw [algebraMap_smul,map_smul]

theorem dualVerma_central_scalar (lam : Wt) (z : Subalgebra.center K U)
    (v : (HighestWeightDuality.dualVermaObj H Δ (τ) (hτ) lam).obj) :
    z.val • v = algebraMap K U (Center.centralCharacter H Δ lam z) • v := by
  apply central_scalar_dual H Δ (NativeVermaExtensions.vermaObj H Δ lam) z
  intro x
  change z.val • (x : Verma.Space H Δ lam) =
    algebraMap K U (Center.centralCharacter H Δ lam z) • (x : Verma.Space H Δ lam)
  rw [algebraMap_smul]
  exact Center.central_smul H Δ lam z x

end BGG.CategoryODuality
