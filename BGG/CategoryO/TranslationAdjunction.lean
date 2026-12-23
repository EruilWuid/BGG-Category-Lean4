import BGG.CategoryO.CentralProjectionHom
import BGG.CategoryO.TensorCategoryAdjunction
import BGG.Verma.FiniteSimpleOrdinaryDual
import BGG.Center.FiniteSimpleTrace

noncomputable section
namespace BGG.TranslationAdjunction
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CategoryO
open TranslationFunctors
open scoped TensorProduct ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
set_option maxHeartbeats 1600000

section Finite
variable {E F : Type u} [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E] [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]
  [Module.Finite K E] [AddCommGroup F] [Module K F] [Module (UniversalEnvelopingAlgebra K L) F]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) F] [SMulCommClass (UniversalEnvelopingAlgebra K L) K F]
  [Module.Finite K F]

/-- Changing the finite tensor factor by a U-linear equivalence gives a native natural isomorphism. -/
def tensorIsoOfEquiv (e : E ≃ₗ[UniversalEnvelopingAlgebra K L] F) :
    tensorFunctor H Δ E ≅ tensorFunctor H Δ F :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _
    (tensorEnvelopingEquiv e (LinearEquiv.refl (UniversalEnvelopingAlgebra K L) X.obj)).toModuleIso) (by
      intro X Y f
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      change tensorEnvelopingEquiv e (LinearEquiv.refl _ Y.obj)
          (tensorEnvelopingMap (LinearMap.id (M := E)) f.hom.hom t) =
        tensorEnvelopingMap (LinearMap.id (M := F)) f.hom.hom
          (tensorEnvelopingEquiv e (LinearEquiv.refl _ X.obj) t)
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add,hx,hy]
      | tmul a x => rfl)

attribute [-instance] LinearMap.instSMul LinearMap.instDistribMulAction
attribute [local instance] TensorCategoryAdjunction.dualModule TensorCategoryAdjunction.dualTower
  TensorCategoryAdjunction.dualComm

/-- Reverse the source and target blocks and replace the tensor factor by its ordinary dual. -/
def betweenAdjOfDualEquiv (χ ψ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (e : Module.Dual K E ≃ₗ[UniversalEnvelopingAlgebra K L] F) :
    between H Δ E χ ψ ⊣ between H Δ F ψ χ := by
  let a := (TensorCategoryAdjunction.adjunction H Δ E).ofNatIsoRight
    ((TensorCategoryAdjunction.dualTensorIso H Δ E).symm ≪≫ tensorIsoOfEquiv H Δ e)
  exact (CentralProjectionHom.projectionRight H Δ χ).comp
    (a.comp (CentralProjectionHom.projectionLeft H Δ ψ))

/-- The block functors with factors E and its actual ordinary dual form an adjoint pair. -/
def betweenDualAdj (χ ψ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) :
    between H Δ E χ ψ ⊣ between H Δ (Module.Dual K E) ψ χ :=
  betweenAdjOfDualEquiv H Δ χ ψ (LinearEquiv.refl _ _)
end Finite
attribute [instance] LinearMap.instSMul LinearMap.instDistribMulAction

/-- Compatibility of the weights is symmetric. -/
theorem reverseCompatible (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam)) :
    Center.IntegralWeight H Δ (lam-mu) := by
  intro i
  obtain ⟨z,hz⟩ := h i
  refine ⟨-z,?_⟩
  rw [show lam - mu = -(mu-lam) by abel,LinearMap.neg_apply,hz,Int.cast_neg]

/-- Two dominant integral members of one ordinary Weyl orbit coincide. -/
theorem dominant_orbit_eq (v : H →ₗ[K] K) (a b : Center.simpleReflectionGroup H Δ)
    (ha : DominantIntegral H Δ (a • v)) (hb : DominantIntegral H Δ (b • v)) :
    a • v = b • v := by
  apply weightLE_antisymm (α := fun i : Δ.support => (rootSystem H).root i) Δ.linearIndepOn_root
  · simpa only [mul_smul,inv_smul_smul] using
      Center.dominantIntegral_weylBounded H Δ (b • v) hb (a * b⁻¹)
  · simpa only [mul_smul,inv_smul_smul] using
      Center.dominantIntegral_weylBounded H Δ (a • v) ha (b * a⁻¹)

/-- The actual highest weight of the ordinary dual is the selected representative for reverse translation. -/
theorem representative_reverse (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
    (hr : Center.IntegralWeight H Δ (lam-mu)) :
    -(RootWords.longest (rootSystem H) Δ • representative H Δ lam mu h) =
      representative H Δ mu lam hr := by
  let ν := representative H Δ lam mu h
  let w := RootWords.longest (rootSystem H) Δ
  letI := Verma.simpleQuotient_finite_of_dominantIntegral H Δ ν (representative_dominant H Δ lam mu h)
  letI := Contragredient.envelopingModule (K:=K) (L:=L) (M:=Verma.SimpleQuotient H Δ ν)
  letI := Contragredient.tower (K:=K) (L:=L) (M:=Verma.SimpleQuotient H Δ ν)
  let e := (Verma.FiniteSimpleOrdinaryDual.dual_equiv_simple H Δ ν (representative_dominant H Δ lam mu h)).some
  letI : Module.Finite K (Verma.SimpleQuotient H Δ (-(w • ν))) := Module.Finite.equiv (e.restrictScalars K)
  have hd := Verma.dominantIntegral_of_simpleQuotient_finite H Δ (-(w • ν))
  let w' : Center.simpleReflectionGroup H Δ := ⟨w.val, by rw [Center.simpleReflectionGroup_eq_weylGroup]; exact w.property⟩
  let a := (Center.exists_dominantIntegral_in_weyl_orbit H Δ h).choose
  let b := (Center.exists_dominantIntegral_in_weyl_orbit H Δ hr).choose
  have he : (w' * a) • (lam-mu) = -(w • ν) := by
    rw [mul_smul,show lam-mu = -(mu-lam) by abel,smul_neg,smul_neg]
    rfl
  change -(w • ν) = b • (lam-mu)
  rw [← he]
  exact dominant_orbit_eq H Δ (lam-mu) (w' * a) b (he.symm ▸ hd)
    (representative_dominant H Δ mu lam hr)

/-- Humphreys 7.2: actual forward and reverse compatible translations are adjoint. -/
def adjunction (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
    (hr : Center.IntegralWeight H Δ (lam-mu)) :
    translation H Δ lam mu h ⊣ translation H Δ mu lam hr := by
  let ν := representative H Δ lam mu h
  let η := representative H Δ mu lam hr
  letI := Verma.simpleQuotient_finite_of_dominantIntegral H Δ ν (representative_dominant H Δ lam mu h)
  letI := Verma.simpleQuotient_finite_of_dominantIntegral H Δ η (representative_dominant H Δ mu lam hr)
  letI := Contragredient.envelopingModule (K:=K) (L:=L) (M:=Verma.SimpleQuotient H Δ ν)
  let e := (Verma.FiniteSimpleOrdinaryDual.dual_equiv_simple H Δ ν (representative_dominant H Δ lam mu h)).some
  have he : Nonempty (Module.Dual K (Verma.SimpleQuotient H Δ ν) ≃ₗ[UniversalEnvelopingAlgebra K L]
      Verma.SimpleQuotient H Δ η) := by rw [show η = -(RootWords.longest (rootSystem H) Δ • ν) from (representative_reverse H Δ lam mu h hr).symm]; exact ⟨e⟩
  exact betweenAdjOfDualEquiv H Δ (Center.centralCharacter H Δ lam) (Center.centralCharacter H Δ mu) he.some
end BGG.TranslationAdjunction
