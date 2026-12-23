import BGG.CategoryO.DualExtOne

/-! The first Ext equivalence actually dualizes short exact sequences (§3.2(e)). -/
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

variable [EnoughProjectives C] {S : ShortComplex C} (hS : S.ShortExact)

include hS in
/-- Compare the chosen projective presentation with a given extension
along the identity of its right hand term. -/
theorem presentation_to_sequence :
    ∃ f : ShortComplex.kernelSequence (Projective.π S.X₃) ⟶ S, f.τ₃ = 𝟙 S.X₃ := by
  let : Epi S.g := hS.epi_g
  obtain ⟨b,hb⟩ := Projective.factors (Projective.π S.X₃) S.g
  have hz : (kernel.ι (Projective.π S.X₃) ≫ b) ≫ S.g = 0 := by
    rw [Category.assoc,hb,kernel.condition]
  obtain ⟨a,ha⟩ := KernelFork.IsLimit.lift' hS.fIsKernel _ hz
  refine ⟨⟨a,b,𝟙 S.X₃,?_,?_⟩,rfl⟩
  · exact ha
  · change b ≫ S.g = Projective.π S.X₃ ≫ 𝟙 S.X₃
    rw [hb,Category.comp_id]

theorem oneEquiv_extClass :
    oneEquiv K D hs S.X₃ S.X₁ hS.extClass = (hS.op.map_of_exact D.functor).extClass := by
  let T := ShortComplex.kernelSequence (Projective.π S.X₃)
  have ht : T.ShortExact := presentation_exact S.X₃
  let : Projective T.X₂ := inferInstanceAs (Projective (Projective.over S.X₃))
  obtain ⟨f,hf⟩ := presentation_to_sequence hS
  have hc : leftBoundary K ht S.X₁ f.τ₁ = hS.extClass := by
    have he := ht.extClass_naturality hS f
    have hh := congrArg (fun a : S.X₃ ⟶ S.X₃ =>
      (Ext.mk₀ a).comp hS.extClass (zero_add 1)) hf
    exact he.trans (hh.trans (Ext.mk₀_id_comp _))
  change presentedEquiv K D hs ht S.X₁ hS.extClass = _
  rw [← hc,presentedEquiv_boundary]
  let φ := D.functor.mapShortComplex.map (ShortComplex.opMap f)
  have hd := (hS.op.map_of_exact D.functor).extClass_naturality
    (ht.op.map_of_exact D.functor) φ
  change (hS.op.map_of_exact D.functor).extClass.comp
      (Ext.mk₀ (D.functor.map f.τ₃.op)) (add_zero 1) =
    (Ext.mk₀ (D.functor.map f.τ₁.op)).comp (ht.op.map_of_exact D.functor).extClass (zero_add 1) at hd
  have hg : D.functor.map f.τ₃.op = 𝟙 d[S.X₃] :=
    (congrArg (fun a : S.X₃ ⟶ S.X₃ => D.functor.map a.op) hf).trans (D.functor.map_id _)
  have hcheck := congrArg (fun a : d[S.X₃] ⟶ d[S.X₃] =>
    (hS.op.map_of_exact D.functor).extClass.comp (Ext.mk₀ a) (add_zero 1)) hg
  exact hd.symm.trans (hcheck.trans (Ext.comp_mk₀_id _))

end BGG.DualExt
