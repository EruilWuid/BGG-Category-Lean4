import BGG.Enveloping.TensorHomAdjunction
import BGG.Lie.CEFreeCohomology

/-! Move the first argument of enveloping Ext into the coefficients of Lie algebra cohomology. -/

noncomputable section

namespace BGG.EnvelopingTensorCohomology

open CategoryTheory CategoryTheory.Abelian CEAugmentation
open scoped ModuleCat.Algebra TensorProduct
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction

universe u

variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L] [NeZero (2 : K)]
variable (E : Type u) [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]

local notation "U" => UniversalEnvelopingAlgebra K L
attribute [local instance] freeTrivialModule
local notation "T" => ModuleCat.of U K
local notation "ε" => (Center.augmentation : U →ₐ[K] K)

/-- Linearity for the restricted field action follows by evaluating enveloping scalars. -/
private def trivialScalarEquiv (X : ModuleCat.{u} U) (e : X ≃+ K)
    (h : ∀ r : K, ∀ x : X, e (algebraMap K U r • x) = r • e x) : X ≃ₗ[K] K where
  toAddEquiv := e
  map_smul' := h

set_option backward.isDefEq.respectTransparency false in
/-- The linear right unit is equivariant if Lie generators kill the right factor. -/
private def tensorUnitIso (X : ModuleCat.{u} U) (t : X ≃ₗ[K] K)
    (hx : ∀ x : L, ∀ c : X, UniversalEnvelopingAlgebra.ι K x • c = 0) :
    (EnvelopingTensorHom.tensorFunctor (K := K) (L := L) E).obj X ≅
    ModuleCat.of U E := by
  letI := tensorEnvelopingModule (K := K) (L := L) (M := E) (N := X)
  letI := tensorEnvelopingModule_isScalarTower (K := K) (L := L) (M := E) (N := X)
  letI := tensorEnvelopingModule_smulCommClass (K := K) (L := L) (M := E) (N := X)
  let e := (TensorProduct.congr (LinearEquiv.refl K E) t).trans (TensorProduct.rid K E)
  let f : (E ⊗[K] X) →ₗ[U] E := envelopingMapOfIota e.toLinearMap (by
    intro x v
    induction v using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]
    | tmul y c =>
      rw [tensorEnvelopingModule_iota_tmul, map_add, hx x c]
      change t c • (UniversalEnvelopingAlgebra.ι K x • y) + t 0 • y =
        UniversalEnvelopingAlgebra.ι K x • (t c • y)
      rw [map_zero, zero_smul, add_zero, smul_comm])
  exact (LinearEquiv.ofBijective f e.bijective).toModuleIso

/-- Tensoring with the trivial representation is equivariantly isomorphic to the original module. -/
def tensorTrivialIso : (EnvelopingTensorHom.tensorFunctor (K := K) (L := L) E).obj T ≅
    ModuleCat.of U E :=
  tensorUnitIso E T (trivialScalarEquiv T (AddEquiv.refl K) (fun r c => by
    change ε (algebraMap K U r) * (c : K) = r * (c : K)
    rw [AlgHom.commutes]
    rfl)) (fun x c => by
      change ε (UniversalEnvelopingAlgebra.ι K x) * (c : K) = 0
      rw [Center.augmentation_iota, zero_mul])

/-- A pure tensor with the canonical field structure of the second bundled module. -/
def tensorPure (X : ModuleCat.{u} U) (e : E) (x : X) :
    (EnvelopingTensorHom.tensorFunctor E).obj X := e ⊗ₜ[K] x

/-- The actual equivariant right unit is scalar multiplication on a pure tensor. -/
theorem tensorTrivialIso_hom_tmul (e : E) (c : T) :
    (tensorTrivialIso E).hom.hom (tensorPure E T e c) = (c : K) • e := rfl

local instance envelopingHasExt : HasExt.{u} (ModuleCat.{u} U) :=
  hasExt_of_enoughProjectives.{u} _

/-- An isomorphism of sources induces a linear equivalence of native Ext groups. -/
private def sourceIsoExt {X X' Y : ModuleCat.{u} U} (e : X ≅ X') (n : ℕ) :
    Ext X' Y n ≃ₗ[K] Ext X Y n := by
  let f := (Ext.mk₀ e.hom).precompOfLinear K Y (zero_add n)
  let g := (Ext.mk₀ e.inv).precompOfLinear K Y (zero_add n)
  have hgf (a : Ext X' Y n) : g (f a) = a := by
    change (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp a (zero_add n)) (zero_add n) = a
    simp only [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp]
  have hfg (a : Ext X Y n) : f (g a) = a := by
    change (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp a (zero_add n)) (zero_add n) = a
    simp only [Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp]
  exact LinearEquiv.ofBijective f ⟨Function.LeftInverse.injective hgf, Function.RightInverse.surjective hfg⟩

/-- The coefficient representation has the internal Hom action on maps to a trivial module. -/
abbrev Coefficient : ModuleCat.{u} U := (EnvelopingTensorHom.homFunctor (K := K) (L := L) E).obj T

/-- Pass from internal Hom into a field-sized target to ordinary scalar-valued maps. -/
private def homToDual (Y : ModuleCat.{u} U) (t : Y ≃ₗ[K] K) :
    (EnvelopingTensorHom.homFunctor E).obj Y ≃ₗ[K] Module.Dual K E :=
  (EnvelopingTensorHom.homScalarEquiv E Y).trans (LinearEquiv.arrowCongr (LinearEquiv.refl K E) t)

/-- Identify the internal dual coefficient object with the ordinary field dual as a vector space. -/
def coefficientEquivDual : Coefficient (K := K) (L := L) E ≃ₗ[K] Module.Dual K E :=
  homToDual E T (trivialScalarEquiv T (AddEquiv.refl K) (fun r c => by
    change ε (algebraMap K U r) * (c : K) = r * (c : K)
    rw [AlgHom.commutes]
    rfl))

/-- An enveloping generator acts on a coefficient by minus precomposition. -/
theorem coefficientEquivDual_iota (x : L) (f : Coefficient (K := K) (L := L) E) (e : E) :
    coefficientEquivDual E (UniversalEnvelopingAlgebra.ι K x • f) e =
      -coefficientEquivDual E f (UniversalEnvelopingAlgebra.ι K x • e) := by
  have h := EnvelopingTensorHom.homScalarEquiv_iota E T x f e
  change coefficientEquivDual E (UniversalEnvelopingAlgebra.ι K x • f) e =
    ε (UniversalEnvelopingAlgebra.ι K x) * coefficientEquivDual E f e -
      coefficientEquivDual E f (UniversalEnvelopingAlgebra.ι K x • e) at h
  rw [Center.augmentation_iota, zero_mul, zero_sub] at h
  exact h

/-- The ordinary Lie algebra cohomology of the internal dual coefficient representation. -/
abbrev DualCohomology (n : ℕ) :=
  CEFreeCohomology.Cohomology (K := K) (L := L) (M := Coefficient (K := K) (L := L) E) n

set_option backward.isDefEq.respectTransparency false in
/-- Enveloping Ext into the trivial module is ordinary cohomology with dual coefficients. -/
def extAsCohomology {m : ℕ} (b : Module.Basis (Fin m) K L) (n : ℕ) :
    Ext (ModuleCat.of U E) T n ≃ₗ[K] DualCohomology (K := K) (L := L) E n :=
  (sourceIsoExt (tensorTrivialIso (K := K) (L := L) E) n).trans
    ((EnvelopingTensorHom.extEquiv E T T n).trans
      (CEFreeCohomology.extEquiv (M := Coefficient (K := K) (L := L) E) b n).symm)

end BGG.EnvelopingTensorCohomology

attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
