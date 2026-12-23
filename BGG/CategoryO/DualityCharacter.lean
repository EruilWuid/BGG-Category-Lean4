import BGG.CategoryO.Duality
import BGG.CategoryO.Multiplicity

/-! Character and composition-multiplicity preservation for the actual native duality. -/
noncomputable section
namespace BGG.CategoryODuality
open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)

/-- Canonical scalar restriction preserves the formal character of a compatible module. -/
theorem formalCharacter_bundle (M : Type u) [AddCommGroup M] [i : Module K M]
    [Module (UniversalEnvelopingAlgebra K L) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K M] :
    (letI := Module.compHom M (algebraMap K (UniversalEnvelopingAlgebra K L))
     letI := IsScalarTower.of_compHom K (UniversalEnvelopingAlgebra K L) M
     letI : SMulCommClass (UniversalEnvelopingAlgebra K L) K M :=
       ⟨fun a c m => by
         change a • (algebraMap K (UniversalEnvelopingAlgebra K L) c • m) =
           algebraMap K (UniversalEnvelopingAlgebra K L) c • (a • m)
         rw [smul_smul,smul_smul,Algebra.commutes c a]⟩
     formalCharacter H M) = formalCharacter H M := by
  let original := formalCharacter H M
  have e := scalarRestriction_eq (K:=K) (L:=L) (M:=M)
  have transport (j : Module K M)
      (tj : letI := j; IsScalarTower K (UniversalEnvelopingAlgebra K L) M)
      (cj : letI := j; SMulCommClass (UniversalEnvelopingAlgebra K L) K M)
      (e : j = i) :
      (letI := j; letI := tj; letI := cj; formalCharacter H M) = original := by
    cases e
    rfl
  exact transport (Module.compHom M (algebraMap K (UniversalEnvelopingAlgebra K L)))
    (IsScalarTower.of_compHom K (UniversalEnvelopingAlgebra K L) M) _ e
/-- The canonical scalar action on the native dual has the same weight spaces as
the explicitly constructed restricted dual, by an actual linear equivalence. -/
theorem formalCharacter_obj (M : CategoryO.{u,u,u} K L H (nPos H Δ)) :
    formalCharacter H (obj H Δ τ hτ M).obj = formalCharacter H M.obj := by
  funext χ
  let D := obj H Δ τ hτ M
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=D.obj)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=D.obj)
  let T := LieModule.weightSpace D.obj χ
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M.obj)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M.obj)
  letI := τ.dualLieRingModule (M:=M.obj)
  letI := τ.dualLieModule (M:=M.obj)
  let W := τ.weightDualSubmodule (M:=M.obj) H (adjoint_weightSemisimple H)
  letI := τ.weightDualEnvelopingModule (M:=M.obj) H (adjoint_weightSemisimple H)
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L W)
  letI := (envelopingModule_smulCommClass (LieModule.toEnd K L W)).symm
  let e : T ≃ₗ[K] LieModule.weightSpace W χ := {
    toFun := fun v => ⟨v.val, by
      apply (LieModule.mem_weightSpace _ _).mpr
      intro h
      let w : W := v.val
      have he := (LieModule.mem_weightSpace _ _).mp v.property h
      change UniversalEnvelopingAlgebra.ι K (h:L) • w =
        algebraMap K (UniversalEnvelopingAlgebra K L) (χ h) • w at he
      calc
        ⁅h,w⁆ = UniversalEnvelopingAlgebra.ι K (h:L) • w :=
          (envelopingModule_ι_smul (LieModule.toEnd K L W) (h:L) w).symm
        _ = algebraMap K (UniversalEnvelopingAlgebra K L) (χ h) • w := he
        _ = χ h • w := algebraMap_smul (UniversalEnvelopingAlgebra K L) (χ h) w⟩
    invFun := fun v => ⟨v.val, by
      apply (LieModule.mem_weightSpace _ _).mpr
      intro h
      have he := (LieModule.mem_weightSpace _ _).mp v.property h
      change UniversalEnvelopingAlgebra.ι K (h:L) • v.val =
        algebraMap K (UniversalEnvelopingAlgebra K L) (χ h) • v.val
      rw [algebraMap_smul]
      exact (envelopingModule_ι_smul _ _ _).trans he⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun c v => by
      apply Subtype.ext
      let w : W := v.val
      change algebraMap K (UniversalEnvelopingAlgebra K L) c • w = c • w
      exact algebraMap_smul (UniversalEnvelopingAlgebra K L) c w }
  letI := M.property.weightSpace_finite H Δ χ
  have hc := τ.weightDualWeight_character H hτ M.property.2.1 (adjoint_weightSemisimple H) χ
  change (Module.finrank K T : ℤ) = (Module.finrank K (LieModule.weightSpace M.obj χ) : ℤ)
  exact congrArg (fun n : ℕ => (n:ℤ)) (e.finrank_eq.trans hc)

/-- Actual composition multiplicity vectors are preserved by native restricted duality. -/
theorem characterMultiplicity_obj (M : CategoryO.{u,u,u} K L H (nPos H Δ)) :
    characterMultiplicity H Δ (obj H Δ τ hτ M).property =
      characterMultiplicity H Δ M.property := by
  unfold characterMultiplicity
  congr 1
  exact Subtype.ext (formalCharacter_obj H Δ τ hτ M)
end BGG.CategoryODuality
