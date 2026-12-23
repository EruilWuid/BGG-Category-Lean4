import BGG.CategoryO.DualityCharacter
import BGG.CategoryO.Grothendieck
import BGG.CategoryO.Idempotents
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-! Restricted duals of sums and indecomposables, and equality in K₀ (§3.2). -/
set_option Elab.async false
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
open Opposite CategoryTheory.Limits
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
local notation "D" => chevalleyEquivalence H Δ
local notation "dual" => obj H Δ (τ) (hτ)
variable (X Y : CategoryO.{u,u,u} K L H (nPos H Δ))

/-- Projections onto summands detect decompositions. -/
theorem indecomposable_of_idempotents {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    [Nontrivial M] (ht : ∀ p : Module.End A M, IsIdempotentElem p → p = 0 ∨ p = 1) :
    ModuleIndecomposable A M := by
  refine ⟨inferInstance,?_⟩
  intro P Q h
  let p := P.subtype.comp (P.projectionOnto Q h)
  have hp (v : M) (hv : v ∈ P) : p v = v :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left h hv)
  have hi : IsIdempotentElem p := by
    show p * p = p
    exact LinearMap.ext (fun v => hp (p v) (P.projectionOnto Q h v).property)
  rcases ht p hi with hz|ho
  · left
    apply eq_bot_iff.mpr
    intro v hv
    exact (hp v hv).symm.trans (LinearMap.congr_fun hz v)
  · right
    apply eq_bot_iff.mpr
    intro v hv
    have hq : p v = 0 := congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_right h hv)
    exact (LinearMap.congr_fun ho v).symm.trans hq

/-- The class equality uses the injective character map on the actual Grothendieck group. -/
theorem dual_class :
    GrothendieckGroup.classOf (CharacterObject.of (dual X).property) =
      GrothendieckGroup.classOf (CharacterObject.of X.property) := by
  apply (GrothendieckGroup.characterEquiv H Δ).injective
  rw [GrothendieckGroup.characterEquiv_classOf,GrothendieckGroup.characterEquiv_classOf]
  exact Subtype.ext (formalCharacter_obj H Δ (τ) (hτ) X)

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts in
def dualBiprod : dual (X ⊞ Y) ≅ (dual X) ⊞ (dual Y) :=
  (functor H Δ (τ) (hτ)).mapIso (biprod.opIso X Y) ≪≫
    (functor H Δ (τ) (hτ)).mapBiprod (op X) (op Y)

private def bundledEnd (f : Module.End U X.obj) : X ⟶ X :=
  ObjectProperty.homMk (ModuleCat.ofHom f)

theorem dual_indecomposable (hx : ModuleIndecomposable U X.obj) :
    ModuleIndecomposable U (dual X).obj := by
  let : Nontrivial X.obj := hx.1
  let : Nontrivial (dual X).obj := by
    apply not_subsingleton_iff_nontrivial.mp
    intro hs
    have hz := ((dual X).property.formalCharacter_eq_zero_iff H Δ).mpr hs
    rw [formalCharacter_obj] at hz
    exact X.property.formalCharacter_ne_zero H Δ hz
  apply indecomposable_of_idempotents
  intro p hp
  let F := functor H Δ (τ) (hτ)
  let a : F.obj (op X) ⟶ F.obj (op X) := bundledEnd H Δ (dual X) p
  let b : X ⟶ X := (F.preimage a).unop
  have he : F.map b.op = a := by simp [b]
  have ha : a ≫ a = a := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact hp
  have hb : b ≫ b = b := by
    apply Quiver.Hom.op_inj
    apply F.map_injective
    rw [op_comp,F.map_comp,he,ha]
  have hi : IsIdempotentElem b.hom.hom :=
    congrArg (fun g : X ⟶ X => g.hom.hom) hb
  rcases hx.idempotent_eq_zero_or_one b.hom.hom hi with hz|ho
  · have h : b = 0 := by apply ObjectProperty.hom_ext; exact ModuleCat.hom_ext hz
    rw [h,op_zero,F.map_zero] at he
    exact Or.inl (congrArg (fun g : F.obj (op X) ⟶ F.obj (op X) => g.hom.hom) he.symm)
  · have h : b = 𝟙 X := by apply ObjectProperty.hom_ext; exact ModuleCat.hom_ext ho
    rw [h,op_id,F.map_id] at he
    exact Or.inr (congrArg (fun g : F.obj (op X) ⟶ F.obj (op X) => g.hom.hom) he.symm)

end BGG.CategoryODuality
