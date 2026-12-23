import BGG.Weight.RootCosetIntegralPartAction
import BGG.Weight.RootCosetStabilizerTheorem
import BGG.Weight.CompatibleRootCoset

/-! §7.4 with the dependence on the integral subsystem made explicit.
A sum may acquire new integral roots. The unprojected assertion therefore
needs an additional condition on the subsystem of the sum. -/
set_option Elab.async false
noncomputable section
namespace BGG.Weight.RootCosetIntegralPart
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "R" => rootSystem H
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000


def integralPart (x : Wt) : Wt := (project H x x).val

theorem rootSpan_le_of_inclusion {x y : Wt} (h : ∀ a, IntegralRoot H x a → IntegralRoot H y a) :
    RootPairing.rootSpan (integralRootPairing H x) K ≤
      RootPairing.rootSpan (integralRootPairing H y) K := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact ((integralRootPairing H y).rootSpanMem K ⟨a.val,h _ a.property⟩).property

include Δ in
theorem project_same_subsystem {x y : Wt} (h : ∀ a, IntegralRoot H x a ↔ IntegralRoot H y a)
    (z : Wt) : (project H x z).val = (project H y z).val := by
  let u : RootPairing.rootSpan (integralRootPairing H y) K :=
    ⟨(project H x z).val,rootSpan_le_of_inclusion H (fun a => (h a).mp) (project H x z).property⟩
  have he : u = project H y z := by
    apply eq_of_coroots H y Δ
    intro a
    rw [project_coroot]
    exact project_coroot H x z ⟨a.val,(h a.val).mpr a.property⟩
  exact congrArg Subtype.val he

include Δ in
theorem projected_sum {x y : Wt} (h : ∀ a, IntegralRoot H x a ↔ IntegralRoot H y a) :
    (project H x (x+y)).val = integralPart H x + integralPart H y := by
  rw [map_add,AddMemClass.coe_add,project_same_subsystem H Δ h y]
  rfl

include Δ in
theorem integralPart_add {x y : Wt} (h : ∀ a, IntegralRoot H x a ↔ IntegralRoot H y a)
    (hs : ∀ a, IntegralRoot H (x+y) a ↔ IntegralRoot H x a) :
    integralPart H (x+y) = integralPart H x + integralPart H y := by
  exact (project_same_subsystem H Δ hs (x+y)).trans (projected_sum H Δ h)

theorem integral_subset_sum {x y : Wt} (h : ∀ a, IntegralRoot H x a ↔ IntegralRoot H y a)
    (a : H.root) (ha : IntegralRoot H x a) : IntegralRoot H (x+y) a := by
  obtain ⟨j,hj⟩ := (h a).mp ha
  obtain ⟨i,hi⟩ := ha
  exact ⟨i+j,by rw [LinearMap.add_apply,hi,hj,Int.cast_add]⟩

include Δ in
theorem integralPart_add_iff {x y : Wt} (h : ∀ a, IntegralRoot H x a ↔ IntegralRoot H y a) :
    integralPart H (x+y) = integralPart H x + integralPart H y ↔
      ∀ a : H.root, IntegralRoot H (x+y) a →
        (x+y-integralPart H x-integralPart H y) ((R).coroot a) = 0 := by
  have hm : integralPart H x + integralPart H y ∈
      RootPairing.rootSpan (integralRootPairing H (x+y)) K := by
    rw [← projected_sum H Δ h]
    exact rootSpan_le_of_inclusion H (integral_subset_sum H h) (project H x (x+y)).property
  constructor
  · intro he a ha
    rw [sub_sub,← he,LinearMap.sub_apply]
    exact sub_eq_zero.mpr (project_coroot H (x+y) (x+y) ⟨a,ha⟩).symm
  · intro hh
    suffices he : project H (x+y) (x+y) = ⟨_,hm⟩ from congrArg Subtype.val he
    apply eq_of_coroots H (x+y) Δ
    intro a
    have hs := hh a.val a.property
    rw [sub_sub,LinearMap.sub_apply,sub_eq_zero] at hs
    rw [project_coroot]
    exact hs

end BGG.Weight.RootCosetIntegralPart
