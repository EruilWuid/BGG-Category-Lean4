import BGG.CategoryO.RelativeWeightProjective
import Mathlib.Algebra.DirectSum.Module

/-! The ambient Cartan-weight category has enough actual projectives. -/

noncomputable section

namespace BGG.RelativeWeightProjective

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra DirectSum Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
/-- The size-matched ambient Cartan-weight category for direct sums and projective presentations. -/
abbrev AmbientWeightCategory := RelativeWeightModules.Category.{u,u,u} K L H

local notation "W" => AmbientWeightCategory H

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

def directSumModule {I : Type u} (X : I → W) : ModuleCat.{u} U :=
  ModuleCat.of U (⨁ i : I, (X i).obj)

/-- The actual direct sum of Cartan-weight modules inherits the ordinary weight decomposition. -/
theorem directSum_property {I : Type u} (X : I → W) :
    RelativeWeightModules.property K L H (directSumModule H X) := by
  let M := directSumModule H X
  change WeightSemisimple K H M
  let S := ⨆ χ : H →ₗ[K] K, (LieModule.weightSpace M χ).toSubmodule
  have hi (i : I) (v : (X i).obj) : DirectSum.lof U I (fun j => (X j).obj) i v ∈ S := by
    let f : (X i).obj →ₗ[U] M := DirectSum.lof U I (fun j => (X j).obj) i
    let f' : (X i).obj →ₗ⁅K,H⁆ M :=
      (envelopingLinearMapToLie (M := (X i).obj) (P := M) f).restrictLie H
    have hh : (⨆ χ : H →ₗ[K] K, (LieModule.weightSpace (X i).obj χ).toSubmodule).map f'.toLinearMap ≤ S := by
      rw [Submodule.map_iSup]
      apply iSup_le
      intro χ
      rintro _ ⟨v,hv,rfl⟩
      exact Submodule.mem_iSup_of_mem χ (map_weightSpace_le f' χ (LieSubmodule.mem_map_of_mem hv))
    rw [LieSubmodule.iSup_toSubmodule_eq_top.mpr (X i).property,Submodule.map_top] at hh
    exact hh ⟨v,rfl⟩
  apply LieSubmodule.iSup_toSubmodule_eq_top.mp
  change S=⊤
  apply top_unique
  intro x hx
  clear hx
  change (x : ⨁ i : I, (X i).obj) ∈ S
  induction x using DirectSum.induction_on with
  | zero => exact S.zero_mem
  | of i v => exact hi i v
  | add x y hx hy => exact S.add_mem hx hy

/-- The ambient weight category contains the actual enveloping-module direct sum. -/
def directSum {I : Type u} (X : I → W) : W :=
  ⟨directSumModule H X,directSum_property H X⟩

/-- Actual injection of one weight module into the direct sum. -/
def directSumι {I : Type u} (X : I → W) (i : I) : X i ⟶ directSum H X :=
  ObjectProperty.homMk (ModuleCat.ofHom (DirectSum.lof U I (fun j => (X j).obj) i))

/-- Assemble maps from all summands into the actual direct sum map. -/
def directSumDesc {I : Type u} (X : I → W) (M : W) (f : ∀ i, X i ⟶ M) : directSum H X ⟶ M :=
  ObjectProperty.homMk (ModuleCat.ofHom (DirectSum.toModule U I M.obj (fun i => (f i).hom.hom)))

theorem directSumDesc_apply {I : Type u} (X : I → W) (M : W) (f : ∀ i, X i ⟶ M)
    (i : I) (v : (X i).obj) :
    (directSumDesc H X M f).hom.hom ((directSumι H X i).hom.hom v) = (f i).hom.hom v :=
  DirectSum.toModule_lof U (M := fun j : I => ↥(X j).obj) (φ := fun i => (f i).hom.hom) i v

/-- The actual sum of an arbitrary small family of projectives is projective. -/
theorem directSum_projective {I : Type u} (X : I → W) (hX : ∀ i, Projective (X i)) :
    Projective (directSum H X) where
  factors := by
    intro E Q f g hg
    have he (i : I) : ∃ p : X i ⟶ E, p ≫ g = directSumι H X i ≫ f := by
      letI := hX i
      exact Projective.factors _ g
    choose p hp using he
    let m := directSumDesc H X E p
    refine ⟨m,?_⟩
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro v
    have h := congrArg (fun f : X i ⟶ Q => f.hom.hom v) (hp i)
    change g.hom.hom ((p i).hom.hom v) = f.hom.hom ((directSumι H X i).hom.hom v) at h
    change g.hom.hom (m.hom.hom ((directSumι H X i).hom.hom v)) = _
    rw [directSumDesc_apply]
    exact h

include Δ in
/-- Summing the free weight projectives on the actual weight vectors surjects onto the module. -/
theorem exists_projective_presentation (M : W) : Nonempty (ProjectivePresentation M) := by
  let I := Σ χ : H →ₗ[K] K, LieModule.weightSpace M.obj χ
  let X (i : I) := weightProjective H Δ i.1
  let f (i : I) : X i ⟶ M := (homWeightEquiv H Δ i.1 M).symm i.2
  let p := directSumDesc H X M f
  have hsurj : Function.Surjective p.hom.hom := by
    let F := p.hom.hom.restrictScalars K
    have hle : (⨆ χ : H →ₗ[K] K, (LieModule.weightSpace M.obj χ).toSubmodule) ≤ F.range := by
      apply iSup_le
      intro χ
      intro v hv
      let i : I := ⟨χ,⟨v,hv⟩⟩
      let x := weightGenerator H Δ χ
      refine ⟨(directSumι H X i).hom.hom x,?_⟩
      change p.hom.hom ((directSumι H X i).hom.hom x) = v
      rw [directSumDesc_apply]
      have he := congrArg (fun w : LieModule.weightSpace M.obj χ => w.val)
        ((homWeightEquiv H Δ χ M).apply_symm_apply i.2)
      rw [homWeightEquiv_apply] at he
      exact he
    rw [LieSubmodule.iSup_toSubmodule_eq_top.mpr M.property,top_le_iff] at hle
    change Function.Surjective F
    exact LinearMap.range_eq_top.mp hle
  let J := RelativeWeightModules.inclusion K L H
  letI : Epi (J.map p) := (ModuleCat.epi_iff_surjective _).mpr hsurj
  letI : Epi p := J.epi_of_epi_map inferInstance
  letI : Projective (directSum H X) := directSum_projective H X fun i => weightProjective_isProjective H Δ i.1
  exact ⟨⟨directSum H X,p⟩⟩

include Δ in
/-- The entire actual ambient Cartan-weight category has enough projectives. -/
theorem enoughProjectives : EnoughProjectives W where
  presentation M := exists_projective_presentation H Δ M

end BGG.RelativeWeightProjective

