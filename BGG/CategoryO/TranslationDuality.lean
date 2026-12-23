import BGG.CategoryO.RestrictedDualTensor
import BGG.CategoryO.CentralDuality
import BGG.CategoryO.HighestWeightDuality
import BGG.CategoryO.TranslationAdjunction
import Mathlib.CategoryTheory.Whiskering

noncomputable section
namespace BGG.TranslationDuality
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CategoryO
open scoped TensorProduct ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
set_option maxHeartbeats 4000000
attribute [local instance] CategoryODuality.lieRingModule CategoryODuality.lieModule

/-- For a finite simple highest-weight factor choose its actual full transpose pairing. -/
def simpleTranspose (a : H →ₗ[K] K) (ha : DominantIntegral H Δ a) :
    let E := Verma.SimpleQuotient H Δ a
    letI := Verma.simpleLieRingModule H Δ a; letI := Verma.simpleLieModule H Δ a
    letI := τ.dualLieRingModule (M:=E); letI := τ.dualLieModule (M:=E)
    letI := envelopingModule (LieModule.toEnd K L (Module.Dual K E))
    E ≃ₗ[UniversalEnvelopingAlgebra K L] Module.Dual K E := by
  let E := Verma.SimpleQuotient H Δ a
  letI := Verma.simpleLieRingModule H Δ a; letI := Verma.simpleLieModule H Δ a
  letI := Verma.simpleQuotient_finite_of_dominantIntegral H Δ a ha
  letI := τ.dualLieRingModule (M:=E); letI := τ.dualLieModule (M:=E)
  let W := τ.weightDualSubmodule (M:=E) H (adjoint_weightSemisimple H)
  letI := τ.weightDualEnvelopingModule (M:=E) H (adjoint_weightSemisimple H)
  letI := envelopingModule (LieModule.toEnd K L (Module.Dual K E))
  let i := lieHomEnvelopingMap W.incl
  have hi : Function.Bijective i := by
    refine ⟨Subtype.val_injective,fun φ => ⟨⟨φ,?_⟩,rfl⟩⟩
    change φ ∈ ⨆ χ : H →ₗ[K] K, (LieModule.weightSpace (Module.Dual K E) χ).toSubmodule
    rw [LieSubmodule.iSup_toSubmodule_eq_top.mpr (FiniteRepresentation.weightSemisimple (M:=Module.Dual K E) H)]
    trivial
  exact (Verma.simpleQuotient_dual_equiv H Δ τ hτ a).some.symm.trans (LinearEquiv.ofBijective i hi)

/-- Transport restricted duals from a raw Lie module to the native dual of an equivalent bundled
object. The equivalence acts by precomposition, including across different scalar restrictions. -/
def pullDual {V : Type u} [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    (X : CategoryO.{u,u,u} K L H (nPos H Δ))
    (a : X.obj ≃ₗ⁅K,L⁆ V) :
    letI := τ.dualLieRingModule (M:=V); letI := τ.dualLieModule (M:=V)
    letI := τ.weightDualEnvelopingModule (M:=V) H (adjoint_weightSemisimple H)
    τ.weightDualSubmodule (M:=V) H (adjoint_weightSemisimple H) ≃ₗ[UniversalEnvelopingAlgebra K L]
      (CategoryODuality.obj H Δ τ hτ X).obj := by
  letI := τ.dualLieRingModule (M:=V); letI := τ.dualLieModule (M:=V)
  letI := τ.weightDualEnvelopingModule (M:=V) H (adjoint_weightSemisimple H)
  letI := τ.dualLieRingModule (M:=X.obj); letI := τ.dualLieModule (M:=X.obj)
  letI := τ.weightDualEnvelopingModule (M:=X.obj) H (adjoint_weightSemisimple H)
  let f := τ.weightDualEnvelopingMap H (adjoint_weightSemisimple H) a.toLieModuleHom
  let g := τ.weightDualEnvelopingMap H (adjoint_weightSemisimple H) a.symm.toLieModuleHom
  refine LinearEquiv.ofLinearMap f g ?_ ?_
  · apply LinearMap.ext; intro φ; apply Subtype.ext; apply LinearMap.ext; intro x
    exact congrArg φ.val (a.symm_apply_apply x)
  · apply LinearMap.ext; intro φ; apply Subtype.ext; apply LinearMap.ext; intro x
    exact congrArg φ.val (a.apply_symm_apply x)

/-- The native bundled tensor has the same Lie action as the raw tensor, by the generator formula. -/
def rawTensorLieEquiv (a : H →ₗ[K] K) (ha : DominantIntegral H Δ a)
    (X : CategoryO.{u,u,u} K L H (nPos H Δ)) :
    let E := Verma.SimpleQuotient H Δ a
    letI := Verma.simpleQuotient_finite_of_dominantIntegral H Δ a ha
    letI := Verma.simpleLieRingModule H Δ a; letI := Verma.simpleLieModule H Δ a
    ((TranslationFunctors.tensorFunctor H Δ E).obj X).obj ≃ₗ⁅K,L⁆ (E ⊗[K] X.obj) := by
  let E := Verma.SimpleQuotient H Δ a
  letI := Verma.simpleQuotient_finite_of_dominantIntegral H Δ a ha
  letI := Verma.simpleLieRingModule H Δ a; letI := Verma.simpleLieModule H Δ a
  let V := E ⊗[K] X.obj
  letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=E) (N:=X.obj)
  letI := tensorEnvelopingModule_isScalarTower (K:=K) (L:=L) (M:=E) (N:=X.obj)
  let X' := (TranslationFunctors.tensorFunctor H Δ E).obj X
  let e : X'.obj ≃ₗ[UniversalEnvelopingAlgebra K L] V := LinearEquiv.refl _ _
  refine { e.restrictScalars K with map_lie' := ?_ }
  intro x t
  let ρ := LieModule.toEnd K L V
  change (UniversalEnvelopingAlgebra.ι K x • (t : V)) = ρ x (t : V)
  exact envelopingModule_ι_smul (LieModule.toEnd K L V) x t

/-- If the two inputs already have genuine Lie actions, their induced diagonal tensor action
agrees on generators with the Lie tensor used by the pairing. -/
def liftPairing {A B C : Type u} [AddCommGroup A] [Module K A] [LieRingModule L A] [LieModule K L A]
    [AddCommGroup B] [Module K B] [LieRingModule L B] [LieModule K L B]
    [AddCommGroup C] [Module K C] [LieRingModule L C] [LieModule K L C]
    (p : (A ⊗[K] B) ≃ₗ⁅K,L⁆ C) :
    letI := envelopingModule (LieModule.toEnd K L A); letI := envelopingModule_isScalarTower (LieModule.toEnd K L A)
    letI := (envelopingModule_smulCommClass (LieModule.toEnd K L A)).symm
    letI := envelopingModule (LieModule.toEnd K L B); letI := envelopingModule_isScalarTower (LieModule.toEnd K L B)
    letI := (envelopingModule_smulCommClass (LieModule.toEnd K L B)).symm
    letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=A) (N:=B)
    letI := envelopingModule (LieModule.toEnd K L C)
    (A ⊗[K] B) ≃ₗ[UniversalEnvelopingAlgebra K L] C := by
  letI := envelopingModule (LieModule.toEnd K L A); letI := envelopingModule_isScalarTower (LieModule.toEnd K L A)
  letI := (envelopingModule_smulCommClass (LieModule.toEnd K L A)).symm
  letI := envelopingModule (LieModule.toEnd K L B); letI := envelopingModule_isScalarTower (LieModule.toEnd K L B)
  letI := (envelopingModule_smulCommClass (LieModule.toEnd K L B)).symm
  letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=A) (N:=B)
  letI := tensorEnvelopingModule_isScalarTower (K:=K) (L:=L) (M:=A) (N:=B)
  letI := envelopingModule (LieModule.toEnd K L C); letI := envelopingModule_isScalarTower (LieModule.toEnd K L C)
  refine LinearEquiv.ofBijective (Induction.linearOfIota p.toLinearMap ?_) p.toLinearEquiv.bijective
  intro x t
  have he : UniversalEnvelopingAlgebra.ι K x • t = ⁅x,t⁆ := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t u ht hu => simp only [smul_add,lie_add,ht,hu]
    | tmul t u =>
      rw [tensorEnvelopingModule_iota_tmul,TensorProduct.LieModule.lie_tmul_right]
      exact congrArg₂ (fun a b => a ⊗ₜ[K] u + t ⊗ₜ[K] b)
        (envelopingModule_ι_smul (LieModule.toEnd K L A) x t)
        (envelopingModule_ι_smul (LieModule.toEnd K L B) x u)
  exact (congrArg p.toLinearMap he).trans ((p.map_lie x t).trans
    (envelopingModule_ι_smul (LieModule.toEnd K L C) x (p t)).symm)

/-- Native objectwise tensor-duality comparison for a finite highest-weight simple factor. -/
def component (a : H →ₗ[K] K) (ha : DominantIntegral H Δ a) (X : CategoryO.{u,u,u} K L H (nPos H Δ)) :
    let E := Verma.SimpleQuotient H Δ a
    letI := Verma.simpleQuotient_finite_of_dominantIntegral H Δ a ha
    (TranslationFunctors.tensorFunctor H Δ E).obj (CategoryODuality.obj H Δ τ hτ X) ≅
      CategoryODuality.obj H Δ τ hτ ((TranslationFunctors.tensorFunctor H Δ E).obj X) := by
  let E := Verma.SimpleQuotient H Δ a
  letI := Verma.simpleQuotient_finite_of_dominantIntegral H Δ a ha
  letI := Verma.simpleLieRingModule H Δ a; letI := Verma.simpleLieModule H Δ a
  letI := τ.dualLieRingModule (M:=E); letI := τ.dualLieModule (M:=E)
  letI := τ.dualLieRingModule (M:=X.obj); letI := τ.dualLieModule (M:=X.obj)
  letI := τ.dualLieRingModule (M:=E ⊗[K] X.obj); letI := τ.dualLieModule (M:=E ⊗[K] X.obj)
  let W := τ.weightDualSubmodule (M:=X.obj) H (adjoint_weightSemisimple H)
  letI := envelopingModule (LieModule.toEnd K L (Module.Dual K E))
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L (Module.Dual K E))
  letI := (envelopingModule_smulCommClass (LieModule.toEnd K L (Module.Dual K E))).symm
  letI := τ.weightDualEnvelopingModule (M:=X.obj) H (adjoint_weightSemisimple H)
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L W)
  letI := (envelopingModule_smulCommClass (LieModule.toEnd K L W)).symm
  let DX := CategoryODuality.obj H Δ τ hτ X
  let raw := tensorEnvelopingEquiv (simpleTranspose H Δ τ hτ a ha)
    (show DX.obj ≃ₗ[UniversalEnvelopingAlgebra K L] W from LinearEquiv.refl _ _)
  let paired := liftPairing (RestrictedDualTensor.equiv (E:=E) (M:=X.obj) H τ (adjoint_weightSemisimple H) hτ)
  let target := pullDual H Δ τ hτ _ (rawTensorLieEquiv H Δ a ha X)
  exact ObjectProperty.isoMk _ ((raw.trans paired).trans target).toModuleIso

/-- Pure-tensor formula for the bundled comparison, needed for naturality. -/
theorem component_apply (a : H →ₗ[K] K) (ha : DominantIntegral H Δ a)
    (X : CategoryO.{u,u,u} K L H (nPos H Δ)) (e v : Verma.SimpleQuotient H Δ a)
    (φ : (CategoryODuality.obj H Δ τ hτ X).obj) (x : X.obj) :
    letI := Verma.simpleQuotient_finite_of_dominantIntegral H Δ a ha
    ((component H Δ τ hτ a ha X).hom.hom.hom (e ⊗ₜ[K] φ)).val (v ⊗ₜ[K] x) =
      simpleTranspose H Δ τ hτ a ha e v * φ.val x := by
  letI := Verma.simpleQuotient_finite_of_dominantIntegral H Δ a ha
  letI := Verma.simpleLieRingModule H Δ a
  letI := Verma.simpleLieModule H Δ a
  unfold component
  exact RestrictedDualTensor.comparison_tmul H τ (adjoint_weightSemisimple H)
    (simpleTranspose H Δ τ hτ a ha e) φ v x

/-- Naturality in the arbitrary category-O factor. -/
def tensorDualIso (a : H →ₗ[K] K) (ha : DominantIntegral H Δ a) :
    let E := Verma.SimpleQuotient H Δ a
    letI := Verma.simpleQuotient_finite_of_dominantIntegral H Δ a ha
    CategoryODuality.functor H Δ τ hτ ⋙ TranslationFunctors.tensorFunctor H Δ E ≅
      (TranslationFunctors.tensorFunctor H Δ E).op ⋙ CategoryODuality.functor H Δ τ hτ := by
  let E := Verma.SimpleQuotient H Δ a
  letI := Verma.simpleQuotient_finite_of_dominantIntegral H Δ a ha
  refine NatIso.ofComponents (fun X => component H Δ τ hτ a ha X.unop) ?_
  intro X Y f
  apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro t
  let D := CategoryODuality.functor H Δ τ hτ
  let T := TranslationFunctors.tensorFunctor H Δ E
  let l := (component H Δ τ hτ a ha Y.unop).hom.hom.hom.comp
    (T.map (D.map f)).hom.hom
  let r := (D.map (T.op.map f)).hom.hom.comp (component H Δ τ hτ a ha X.unop).hom.hom.hom
  change l t = r t
  induction t using TensorProduct.induction_on with
  | zero => exact (map_zero l).trans (map_zero r).symm
  | add t u ht hu =>
    exact (map_add l t u).trans ((congrArg₂ (· + ·) ht hu).trans (map_add r t u).symm)
  | tmul e φ =>
    apply Subtype.ext; apply LinearMap.ext; intro z
    let l' := (l (e ⊗ₜ[K] φ)).val
    let r' := (r (e ⊗ₜ[K] φ)).val
    change l' z = r' z
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero l').trans (map_zero r').symm
    | add z w hz hw =>
      exact (map_add l' z w).trans ((congrArg₂ (· + ·) hz hw).trans (map_add r' z w).symm)
    | tmul v y =>
      change ((component H Δ τ hτ a ha Y.unop).hom.hom.hom (e ⊗ₜ[K]
        ((CategoryODuality.map H Δ τ hτ f.unop).hom.hom φ))).val (v ⊗ₜ[K] y) =
        ((component H Δ τ hτ a ha X.unop).hom.hom.hom (e ⊗ₜ[K] φ)).val
          (v ⊗ₜ[K] f.unop.hom.hom y)
      calc
        _ = simpleTranspose H Δ τ hτ a ha e v *
            ((CategoryODuality.map H Δ τ hτ f.unop).hom.hom φ).val y :=
          component_apply H Δ τ hτ a ha Y.unop e v _ y
        _ = simpleTranspose H Δ τ hτ a ha e v * φ.val (f.unop.hom.hom y) := rfl
        _ = _ := (component_apply H Δ τ hτ a ha X.unop e v φ (f.unop.hom.hom y)).symm

/-- Block translation commutes naturally with the restricted duality on the two central blocks. -/
def translationDualIso (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam)) :
    CentralDuality.blockFunctor H Δ τ hτ (Center.centralCharacter H Δ lam) ⋙
      TranslationFunctors.translation H Δ lam mu h ≅
    (TranslationFunctors.translation H Δ lam mu h).op ⋙
      CentralDuality.blockFunctor H Δ τ hτ (Center.centralCharacter H Δ mu) := by
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let a := TranslationFunctors.representative H Δ lam mu h
  let ha := TranslationFunctors.representative_dominant H Δ lam mu h
  letI := Verma.simpleQuotient_finite_of_dominantIntegral H Δ a ha
  let I := centralCategoryToO H Δ χ
  let T := TranslationFunctors.tensorFunctor H Δ (Verma.SimpleQuotient H Δ a)
  let P := TranslationFunctors.projection H Δ ψ
  let i := Functor.isoWhiskerLeft I.op (Functor.isoWhiskerRight (tensorDualIso H Δ τ hτ a ha) P)
  let j := Functor.isoWhiskerLeft (I.op ⋙ T.op) (CentralDuality.projectDualIso H Δ τ hτ ψ)
  exact i ≪≫ j
end BGG.TranslationDuality
attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
