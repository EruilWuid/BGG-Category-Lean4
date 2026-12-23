import BGG.Weight.RationalIntegralSubsystem
import BGG.Weight.RootCosetStabilizerTheorem
import BGG.Weight.RootCosetRationalPart

/-! The action of a root-coset stabilizer on the rational span of its integral roots. -/

noncomputable section

namespace BGG.Weight.RootCosetSubsystemLift

open Module LieAlgebra.IsKilling BGG.Verma.FiniteSimpleRationalNorm RationalIntegralSubsystem
open scoped Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat
  Verma.FiniteSimpleRationalNorm.cartanRat

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (ξ : H →ₗ[K] K)

local notation "R" => RootPairing.rootSpan (rootSystem H) ℚ
local notation "S" => RootPairing.rootSpan (integralRootPairing H ξ) ℚ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- Each root-coset stabilizer element acts on the subsystem through a rational Weyl element. -/
theorem exists_lift (g : rootCosetStabilizer H ξ) :
    ∃ w : (system H ξ).weylGroup, ∀ x : S,
      (rootInclusion H ξ (w • x)).val = g.val • (rootInclusion H ξ x).val := by
  rcases g with ⟨g,hg⟩
  have hi := rootCosetStabilizer_le_integralReflectionGroup H ξ hg
  change ∃ w : (system H ξ).weylGroup, ∀ x : S,
    (rootInclusion H ξ (w • x)).val = g • (rootInclusion H ξ x).val
  clear hg
  induction hi using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    refine ⟨RootPairing.weylGroup.ofIdx (system H ξ) i, fun x => ?_⟩
    change (rootInclusion H ξ ((system H ξ).reflection i x)).val =
      (rootSystem H).reflection i.val (rootInclusion H ξ x).val
    rw [rootInclusion_reflection]
    exact coe_reflection H i.val (rootInclusion H ξ x)
  | one => exact ⟨1,fun x => by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u*v,fun x => by rw [mul_smul,mul_smul,hu,hv]⟩
  | inv a _ ha =>
    obtain ⟨u,hu⟩ := ha
    refine ⟨u⁻¹,fun x => ?_⟩
    have he := congrArg (fun z : H →ₗ[K] K => a⁻¹ • z) (hu (u⁻¹ • x))
    simpa only [smul_inv_smul,inv_smul_smul] using he.symm

/-- Ambient root automorphisms preserve the rational span of the whole root system. -/
theorem rootSpan_smul_mem (g : (rootSystem H).Aut) {x : H →ₗ[K] K} (hx : x ∈ R) :
    g • x ∈ R := by
  let f := g.weightEquiv.toLinearMap.restrictScalars ℚ
  have h : R ≤ (R).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change g.weightMap ((rootSystem H).root i) ∈ R
    rw [g.toHom.root_weightMap_apply]
    exact ((rootSystem H).rootSpanMem ℚ _).property
  exact h hx

/-- On a rational weight every stabilizer displacement lies in the subsystem span. -/
theorem displacement_mem (g : rootCosetStabilizer H ξ) (x : R) :
    g.val • x.val - x.val ∈ S := by
  rcases g with ⟨g,hg⟩
  have hi := rootCosetStabilizer_le_integralReflectionGroup H ξ hg
  suffices h : ∀ x : R, g • x.val - x.val ∈ S from h x
  clear hg
  induction hi using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    intro x
    change (rootSystem H).reflection i.val x.val - x.val ∈ S
    rw [← coe_reflection H i.val x, RootPairing.reflection_apply]
    let q := (rationalPairing H).coroot' i.val x
    let r := (rationalPairing H).root i.val
    let f := (R).subtype
    change f (x - q • r) - f x ∈ S
    rw [map_sub f x (q • r), f.map_smul q r]
    have hr : f r ∈ S := (integralRootPairing H ξ).rootSpanMem ℚ i |>.property
    simpa only [sub_sub_cancel_left] using (S).neg_mem ((S).smul_mem q hr)
  | one =>
    intro x
    simpa using (S).zero_mem
  | mul a b _ _ ha hb =>
    intro x
    let bx : R := ⟨b • x.val,rootSpan_smul_mem H b x.property⟩
    rw [mul_smul]
    exact (sub_add_sub_cancel (a • (b • x.val)) (b • x.val) x.val) ▸ (S).add_mem (ha bx) (hb x)
  | inv a _ ha =>
    intro x
    let ax : R := ⟨a⁻¹ • x.val,rootSpan_smul_mem H a⁻¹ x.property⟩
    have he : a • (a⁻¹ • x.val) - a⁻¹ • x.val ∈ S := ha ax
    rw [smul_inv_smul] at he
    simpa only [neg_sub] using (S).neg_mem he

/-- Removing a fixed component projects a rational weight into the integral subsystem while
preserving its displacements under the actual root-coset stabilizer. -/
theorem exists_subsystem_part (x : R) :
    ∃ y : S, ∀ g : rootCosetStabilizer H ξ,
      g.val • x.val - x.val = g.val • y.val - y.val := by
  letI := Center.rootAutomorphism_finite (rootSystem H)
  letI := Fintype.ofFinite (rootCosetStabilizer H ξ)
  let ρ := RootCosetRationalPart.action H ξ
  let a := Center.finiteGroupAverage ρ x.val
  have hm : x.val - a ∈ S :=
    RootCosetRationalPart.sub_average_mem ρ S x.val (fun g => displacement_mem H ξ g x)
  refine ⟨⟨x.val-a,hm⟩,?_⟩
  intro g
  change ρ g x.val - x.val = ρ g (x.val-a) - (x.val-a)
  rw [map_sub,show ρ g a = a from Center.finiteGroupAverage_invariant ρ x.val g]
  abel

end BGG.Weight.RootCosetSubsystemLift