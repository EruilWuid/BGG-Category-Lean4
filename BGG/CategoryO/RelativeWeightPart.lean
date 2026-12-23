import BGG.CategoryO.RelativeWeightEnoughProjectives
import BGG.Weight.RestrictedDualStable
import BGG.Weight.RestrictedDualRealization

/-! The ambient weight part of an arbitrary enveloping representation and its lifting property. -/

noncomputable section

namespace BGG.RelativeWeightPart

open CategoryTheory Module LieAlgebra.IsKilling
open RelativeWeightProjective
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => AmbientWeightCategory H

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

/-- The full sum of ordinary Cartan weight spaces is stable under the enveloping algebra. -/
def submodule (M : ModuleCat.{u} U) : Submodule U M :=
  lieSubmoduleToEnveloping (ordinaryWeightLieSubmodule H (V := M) (adjoint_weightSemisimple H))

theorem mem_submodule (M : ModuleCat.{u} U) (m : M) :
    m ∈ submodule H M ↔ m ∈ ordinaryWeightPart (V := M) H := Iff.rfl

/-- Every vector of the weight part is a finite sum of weight vectors of the weight part itself. -/
theorem weightSemisimple (M : ModuleCat.{u} U) :
    RelativeWeightModules.property K L H (ModuleCat.of U (submodule H M)) := by
  let V := ModuleCat.of U (submodule H M)
  let : LieRingModule L V := RelativeWeightModules.envelopingLieRing K L V
  let : LieModule K L V := RelativeWeightModules.envelopingLieModule K L V
  change WeightSemisimple K H V
  apply LieSubmodule.iSup_toSubmodule_eq_top.mp
  let S : Submodule K V := ⨆ χ : H →ₗ[K] K, (LieModule.weightSpace V χ).toSubmodule
  let j : V →ₗ[K] M := (submodule H M).subtype.restrictScalars K
  have h : ordinaryWeightPart (V := M) H ≤ S.map j := by
    apply iSup_le
    intro χ x hx
    let z : V := ⟨x,le_iSup (fun ψ : H →ₗ[K] K => (LieModule.weightSpace M ψ).toSubmodule) χ hx⟩
    have hz : z ∈ LieModule.weightSpace V χ := by
      apply (LieModule.mem_weightSpace _ _).mpr
      intro a
      apply Subtype.ext
      exact (LieModule.mem_weightSpace _ _).mp hx a
    exact ⟨z,Submodule.mem_iSup_of_mem χ hz,rfl⟩
  change S = ⊤
  apply top_unique
  intro z _
  obtain ⟨v,hv,he⟩ := h ((mem_submodule H M (j z)).mp z.property)
  have eq : v = z := Subtype.ext he
  exact eq ▸ hv

/-- The Cartan weight part as an object of the ambient abelian category. -/
def obj (M : ModuleCat.{u} U) : W :=
  ⟨ModuleCat.of U (submodule H M),weightSemisimple H M⟩

/-- A Cartan-equivariant map sends the ordinary weight part into the ordinary weight part. -/
theorem cartan_map_mem {M N : ModuleCat.{u} U} (f : M →ₗ⁅K,H⁆ N) {m : M} (hm : m ∈ submodule H M) :
    f m ∈ submodule H N := by
  have h : ordinaryWeightPart (V := M) H ≤ (ordinaryWeightPart (V := N) H).comap (f.restrictScalars K) := by
    apply iSup_le
    intro χ x hx
    exact Submodule.mem_iSup_of_mem χ (map_weightSpace_le f χ (LieSubmodule.mem_map_of_mem hx))
  exact h hm

theorem map_mem {M N : ModuleCat.{u} U} (f : M →ₗ[U] N) {m : M} (hm : m ∈ submodule H M) :
    f m ∈ submodule H N := cartan_map_mem H ((envelopingLinearMapToLie f).restrictLie H) hm

/-- Maps from actual weight modules take values in the weight part. -/
theorem lift_mem {X : W} {N : ModuleCat.{u} U} (f : X.obj →ₗ[U] N) (x : X.obj) :
    f x ∈ submodule H N := by
  have htop : ordinaryWeightPart (V := X.obj) H = ⊤ :=
    LieSubmodule.iSup_toSubmodule_eq_top.mpr X.property
  exact map_mem H f (show x ∈ ordinaryWeightPart (V := X.obj) H by rw [htop]; trivial)

/-- Corestrict an enveloping-linear map to the actual Cartan weight part. -/
def lift {X : W} {N : ModuleCat.{u} U} (f : X.obj →ₗ[U] N) : X ⟶ obj H N :=
  ObjectProperty.homMk (ModuleCat.ofHom (f.codRestrict (submodule H N) (lift_mem H f)))

/-- The inclusion of the actual weight part in the given enveloping module. -/
def inclusion (M : ModuleCat.{u} U) : (obj H M).obj ⟶ M :=
  ModuleCat.ofHom (submodule H M).subtype

/-- The Cartan weight part is functorial under enveloping-linear maps. -/
def functor : ModuleCat.{u} U ⥤ W where
  obj := obj H
  map {M N} f := lift H (f.hom.comp (submodule H M).subtype)
  map_id M := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- Factoring through the weight part gives a bijection on maps out of a weight module. -/
def homEquiv (X : W) (M : ModuleCat.{u} U) : (X.obj ⟶ M) ≃ (X ⟶ obj H M) where
  toFun f := lift H f.hom
  invFun g := g.hom ≫ inclusion H M
  left_inv f := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
  right_inv g := by apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl

/-- Inclusion of weight modules is left adjoint to passage to the ordinary weight part. -/
def adjunction : RelativeWeightModules.inclusion K L H ⊣ functor H :=
  Adjunction.mkOfHomEquiv {
    homEquiv := homEquiv H
    homEquiv_naturality_left_symm := by intros; rfl
    homEquiv_naturality_right := by
      intros
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl }

end BGG.RelativeWeightPart
