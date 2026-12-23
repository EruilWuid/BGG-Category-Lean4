import BGG.CategoryO.DualExtBoundary
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! Linear duality of first extension groups for a contravariant equivalence (§3.2(e)). -/
set_option Elab.async false
noncomputable section
namespace BGG.DualExt
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
universe u v w
variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [Abelian C]
  [Linear K C] [HasExt.{w} C]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable (K) (D : Cᵒᵖ ≌ C) [D.functor.Additive]
local notation "F" => CategoryTheory.Equivalence.functor D
local notation "d[" X "]" => CategoryTheory.Functor.obj (F) (Opposite.op X)
variable (hs : ∀ {X Y : C} (a : K) (f : X ⟶ Y),
    D.functor.map (a • f).op = a • D.functor.map f.op)

/-- Pullback on morphisms, with inverse from full faithfulness. -/
def homEquiv (X Y : C) : (X ⟶ Y) ≃ₗ[K] (d[Y] ⟶ d[X]) where
  toFun f := D.functor.map f.op
  invFun g := (D.functor.preimage g).unop
  left_inv f := by simp
  right_inv g := by simp
  map_add' f g := by simp
  map_smul' a f := hs a f

variable {S : ShortComplex C} (hS : S.ShortExact) (Y : C)

/-- A map extends along the first arrow exactly when its dual lifts along
the last arrow of the dual sequence. -/
theorem factors_iff (f : S.X₁ ⟶ Y) :
    (∃ g : S.X₂ ⟶ Y, S.f ≫ g = f) ↔
    (∃ g : d[Y] ⟶ d[S.X₂], g ≫ D.functor.map S.f.op = D.functor.map f.op) := by
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨D.functor.map g.op,by rw [← D.functor.map_comp,op_comp]⟩
  · rintro ⟨g,hg⟩
    refine ⟨(D.functor.preimage g).unop,?_⟩
    apply Quiver.Hom.op_inj
    apply D.functor.map_injective
    rw [op_comp,Quiver.Hom.op_unop,D.functor.map_comp,D.functor.map_preimage,hg]

include hs in
theorem boundary_ker (f : S.X₁ ⟶ Y) :
    leftBoundary K hS Y f = 0 ↔
      rightBoundary K (hS.op.map_of_exact D.functor) d[Y] (homEquiv K D hs _ _ f) = 0 := by
  rw [left_zero_iff,right_zero_iff]
  exact factors_iff D Y f

variable [Projective S.X₂]

/-- The same presentation works on the right after duality because its
middle object becomes injective. -/
def presentedEquiv : Ext S.X₃ Y 1 ≃ₗ[K] Ext d[Y] d[S.X₃] 1 := by
  let T := S.op.map D.functor
  have ht : T.ShortExact := hS.op.map_of_exact D.functor
  let : Injective T.X₂ := (D.map_injective_iff (op S.X₂)).mpr inferInstance
  let a := homEquiv K D hs S.X₁ Y
  let b := rightBoundary K ht d[Y]
  exact boundaryEquiv K (leftBoundary K hS Y) (b.comp a.toLinearMap)
    (left_surjective K hS Y) ((right_surjective K ht d[Y]).comp a.surjective)
    (boundary_ker K D hs hS Y)

theorem presentedEquiv_boundary (f : S.X₁ ⟶ Y) :
    presentedEquiv K D hs hS Y (leftBoundary K hS Y f) =
      rightBoundary K (hS.op.map_of_exact D.functor) d[Y] (D.functor.map f.op) := by
  unfold presentedEquiv
  exact boundaryEquiv_apply _ _ _ _ _ _ _

/-- Exactness of the standard presentation chosen by enough projectives. -/
theorem presentation_exact [EnoughProjectives C] (X : C) :
    (ShortComplex.kernelSequence (Projective.π X)).ShortExact where
  exact := ShortComplex.kernelSequence_exact (Projective.π X)
  mono_f := inferInstanceAs (Mono (kernel.ι (Projective.π X)))
  epi_g := inferInstanceAs (Epi (Projective.π X))

/-- First Ext with no presentation as an input. -/
def oneEquiv [EnoughProjectives C] (X Y : C) :
    Ext X Y 1 ≃ₗ[K] Ext d[Y] d[X] 1 := by
  let S := ShortComplex.kernelSequence (Projective.π X)
  have h : S.ShortExact := presentation_exact X
  let : Projective S.X₂ := inferInstanceAs (Projective (Projective.over X))
  exact presentedEquiv K D hs h Y

end BGG.DualExt
