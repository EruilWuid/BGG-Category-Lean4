import BGG.Lie.CartanRelativeEvaluation
import BGG.Lie.CartanRelativeNaturality
import BGG.CategoryO.RelativeWeightEnoughProjectives

/-! Actual projective terms representing the relative Cartan cochains. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open RelativeWeightProjective
open scoped ModuleCat.Algebra DirectSum Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => AmbientWeightCategory H
local notation "I[" n "]" => Fin (Module.finrank K (⋀[K]^n (Space H)))

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

/-- A map out of the actual ambient direct sum is equivalent to its family of restriction maps. -/
def directSumHom {I : Type u} (X : I → W) (M : W) :
    (directSum H X ⟶ M) ≃ₗ[K] ((i : I) → X i ⟶ M) := by
  let F : (directSum H X ⟶ M) →ₗ[K] ((i : I) → X i ⟶ M) :=
    { toFun := fun f i => directSumι H X i ≫ f
      map_add' := fun f g => funext fun i => Preadditive.comp_add _ _ _ (directSumι H X i) f g
      map_smul' := fun a f => funext fun i => Linear.comp_smul _ _ _ (directSumι H X i) a f }
  apply LinearEquiv.ofBijective F
  constructor
  · intro f g h
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro v
    exact congrArg (fun a : (i : I) → X i ⟶ M => (a i).hom.hom v) h
  · intro f
    refine ⟨directSumDesc H X M f,funext fun i => ?_⟩
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact directSumDesc_apply H X M f i v

/-- The actual relative chain term is the sum of homogeneous free ambient projectives
indexed by the exterior weight basis. -/
abbrev ProjectiveTermIndex (n : ℕ) : Type u := ULift.{u} I[n]

def projectiveTerm (n : ℕ) : W :=
  directSum H (fun i : ProjectiveTermIndex H n => weightProjective H Δ (exteriorWeight H Δ n i.down))

theorem projectiveTerm_projective (n : ℕ) : Projective (projectiveTerm H Δ n) :=
  directSum_projective H _ (fun i => weightProjective_isProjective H Δ (exteriorWeight H Δ n i.down))

/-- The actual term generator at one exterior basis label. -/
def termGenerator (n : ℕ) (i : I[n]) : (projectiveTerm H Δ n).obj :=
  (directSumι H (fun j : ProjectiveTermIndex H n => weightProjective H Δ (exteriorWeight H Δ n j.down))
    (ULift.up i)).hom.hom
    (weightGenerator H Δ (exteriorWeight H Δ n i))

/-- Forget the universe lift on the actual finite exterior index. -/
def indexedWeightEquiv (n : ℕ) (M : W) :
    ((i : ProjectiveTermIndex H n) → LieModule.weightSpace M.obj (exteriorWeight H Δ n i.down)) ≃ₗ[K]
      ((i : I[n]) → LieModule.weightSpace M.obj (exteriorWeight H Δ n i)) where
  toFun v i := v (ULift.up i)
  invFun v i := v i.down
  left_inv v := by funext i; cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Hom out of the actual projective term represents the relative cochain space. -/
def termHomEquiv (n : ℕ) (M : W) :
    (projectiveTerm H Δ n ⟶ M) ≃ₗ[K] RelativeCochains (M := M.obj) H n :=
  (directSumHom H (fun i : ProjectiveTermIndex H n => weightProjective H Δ (exteriorWeight H Δ n i.down)) M).trans
    ((LinearEquiv.piCongrRight (fun i : ProjectiveTermIndex H n =>
      homWeightEquiv H Δ (exteriorWeight H Δ n i.down) M)).trans
      ((indexedWeightEquiv H Δ n M).trans (basisEvaluationEquiv H Δ n M.obj).symm))

theorem termHomEquiv_apply (n : ℕ) (M : W) (f : projectiveTerm H Δ n ⟶ M) (i : I[n]) :
    termHomEquiv H Δ n M f (exteriorBasis H Δ n i) = f.hom.hom (termGenerator H Δ n i) := by
  let X (j : ProjectiveTermIndex H n) := weightProjective H Δ (exteriorWeight H Δ n j.down)
  let v := indexedWeightEquiv H Δ n M
    ((LinearEquiv.piCongrRight (fun j : ProjectiveTermIndex H n =>
      homWeightEquiv H Δ (exteriorWeight H Δ n j.down) M)) (directSumHom H X M f))
  have hn := congrArg
    (fun a : (j : I[n]) → LieModule.weightSpace M.obj (exteriorWeight H Δ n j) => (a i).val)
    ((basisEvaluationEquiv H Δ n M.obj).apply_symm_apply v)
  change (basisEvaluationEquiv H Δ n M.obj (termHomEquiv H Δ n M f) i).val = (v i).val at hn
  rw [basisEvaluationEquiv_apply] at hn
  change termHomEquiv H Δ n M f (exteriorBasis H Δ n i) =
    (homWeightEquiv H Δ (exteriorWeight H Δ n i) M (directSumι H X (ULift.up i) ≫ f)).val at hn
  rw [homWeightEquiv_apply] at hn
  exact hn

/-- The representing equivalence is natural in the actual coefficient module. -/
theorem termHomEquiv_natural (n : ℕ) {M N : W} (f : projectiveTerm H Δ n ⟶ M) (g : M ⟶ N) :
    termHomEquiv H Δ n N (f ≫ g) = relativeMap H g.hom n (termHomEquiv H Δ n M f) := by
  have h : (termHomEquiv H Δ n N (f ≫ g)).toLinearMap =
      (relativeMap H g.hom n (termHomEquiv H Δ n M f)).toLinearMap := by
    apply (exteriorBasis H Δ n).ext
    intro i
    change termHomEquiv H Δ n N (f ≫ g) (exteriorBasis H Δ n i) =
      relativeMap H g.hom n (termHomEquiv H Δ n M f) (exteriorBasis H Δ n i)
    rw [relativeMap_apply,termHomEquiv_apply,termHomEquiv_apply]
    rfl
  apply LieModuleHom.ext
  exact LinearMap.congr_fun h

/-- The actual relative boundary is the morphism representing the natural differential. -/
def projectiveBoundary (n : ℕ) : projectiveTerm H Δ (n+1) ⟶ projectiveTerm H Δ n :=
  (termHomEquiv H Δ (n+1) (projectiveTerm H Δ n)).symm
    (relativeDifferential H Δ n
      (termHomEquiv H Δ n (projectiveTerm H Δ n) (𝟙 (projectiveTerm H Δ n))))

/-- Precomposition by this boundary gives the actual relative cochain differential. -/
theorem termHomEquiv_boundary (n : ℕ) (M : W) (f : projectiveTerm H Δ n ⟶ M) :
    termHomEquiv H Δ (n+1) M (projectiveBoundary H Δ n ≫ f) =
      relativeDifferential H Δ n (termHomEquiv H Δ n M f) := by
  rw [termHomEquiv_natural]
  have he := (termHomEquiv H Δ (n+1) (projectiveTerm H Δ n)).apply_symm_apply
    (relativeDifferential H Δ n (termHomEquiv H Δ n (projectiveTerm H Δ n) (𝟙 (projectiveTerm H Δ n))))
  change termHomEquiv H Δ (n+1) (projectiveTerm H Δ n) (projectiveBoundary H Δ n) = _ at he
  rw [he,← relativeDifferential_natural]
  rw [← termHomEquiv_natural, Category.id_comp]

/-- Consecutive actual relative projective boundaries compose to zero. -/
theorem projectiveBoundary_squared (n : ℕ) :
    projectiveBoundary H Δ (n+1) ≫ projectiveBoundary H Δ n = 0 := by
  apply (termHomEquiv H Δ (n+2) (projectiveTerm H Δ n)).injective
  rw [termHomEquiv_boundary, map_zero]
  have h := termHomEquiv_boundary H Δ n (projectiveTerm H Δ n) (𝟙 (projectiveTerm H Δ n))
  rw [Category.comp_id] at h
  rw [h]
  exact relativeDifferential_squared H Δ n _

end BGG.Lie.CartanQuotient

