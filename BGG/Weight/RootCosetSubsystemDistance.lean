import BGG.Weight.RootCosetSubsystemLift
import BGG.Weight.RationalWeylDistance

/-! Orbit-distance rigidity for the integral Weyl group of an arbitrary weight. -/

noncomputable section

namespace BGG.Weight.RootCosetSubsystemDistance

open Module LieAlgebra.IsKilling BGG.Verma.FiniteSimpleRationalNorm
open RationalIntegralSubsystem RootCosetSubsystemLift RationalWeylDistance RationalWeylInvariantForm
open scoped Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat
  Verma.FiniteSimpleRationalNorm.cartanRat

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (ξ : H →ₗ[K] K)
  (B : (rationalPairing H).Base) (C : (system H ξ).Base)

local notation "R" => RootPairing.rootSpan (rootSystem H) ℚ
local notation "S" => RootPairing.rootSpan (integralRootPairing H ξ) ℚ
local notation "P" => rationalPairing H

local instance integralFintype : Fintype {a : H.root // IntegralRoot H ξ a} := Fintype.ofFinite _

local instance integralAnisotropic : (integralRootPairing H ξ).IsAnisotropic := by
  letI : (integralRootPairing H ξ).IsValuedIn ℚ := RootPairing.IsValuedIn.trans (integralRootPairing H ξ) ℚ ℤ
  exact (integralRootPairing H ξ).isAnisotropic_of_isValuedIn ℚ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

/-- A relative face condition measured on the integral-coroot walls in the full rational space. -/
def InSubsystemFace (x y : R) : Prop :=
  (∀ i : C.support, 0 ≤ (P).coroot' i.val.val x) ∧
  (∀ i : C.support, 0 ≤ (P).coroot' i.val.val y) ∧
  ∀ i : C.support, (P).coroot' i.val.val x = 0 → (P).coroot' i.val.val y = 0

/-- Matching displacements under the stabilizer determine every integral coroot evaluation. -/
theorem rational_coroot_eq (x y : R)
    (h : ∀ g : rootCosetStabilizer H ξ, g.val • x.val - x.val = g.val • y.val - y.val)
    (i : {a : H.root // IntegralRoot H ξ a}) :
    (P).coroot' i.val x = (P).coroot' i.val y := by
  let g : rootCosetStabilizer H ξ :=
    ⟨RootPairing.Equiv.reflection (rootSystem H) i.val,
      integralReflection_mem_rootCosetStabilizer H ξ i.val i.property⟩
  have he := h g
  change (rootSystem H).reflection i.val x.val - x.val =
    (rootSystem H).reflection i.val y.val - y.val at he
  rw [← coe_reflection H i.val x, ← coe_reflection H i.val y] at he
  have hd : (P).reflection i.val x - x = (P).reflection i.val y - y := Subtype.ext he
  rw [RootPairing.reflection_apply, RootPairing.reflection_apply] at hd
  have hn : -((P).coroot' i.val x • (P).root i.val) = -((P).coroot' i.val y • (P).root i.val) := by
    convert hd using 1 <;> abel
  exact smul_left_injective ℚ ((P).ne_zero i.val) (neg_injective hn)

/-- An ambient Weyl lift of a stabilizer element satisfies the same distance inequality as
the subsystem reflection group, with equality only on a fixed orbit point. -/
theorem orbit_distance (x y : R) (hf : InSubsystemFace H ξ C x y)
    (g : rootCosetStabilizer H ξ) (v : (P).weylGroup)
    (hv : ∀ a : R, (v • a).val = g.val • a.val) :
    distanceSq (P) B x y ≤ distanceSq (P) B x (v • y) ∧
      (distanceSq (P) B x (v • y) = distanceSq (P) B x y → v • y = y) := by
  obtain ⟨z,hz⟩ := exists_subsystem_part H ξ y
  obtain ⟨w,hw⟩ := exists_lift H ξ g
  let f := (form (P) B x).comp (rootInclusion H ξ)
  have hcor (i : C.support) : (system H ξ).coroot' i z = (P).coroot' i.val.val y := by
    rw [coroot_eq]
    exact (rational_coroot_eq H ξ y (rootInclusion H ξ z) hz i.val).symm
  have hfroot (i : C.support) : f ((system H ξ).root i) =
      (1/2 : ℚ) * (P).coroot' i.val.val x * form (P) B ((P).root i.val.val) ((P).root i.val.val) := by
    change form (P) B x (rootInclusion H ξ ((system H ξ).root i)) = _
    rw [rootInclusion_root, form_root]
  obtain ⟨hle,heq⟩ := linearForm_max_rigid (system H ξ) C z
    (fun i => (hcor i).symm ▸ hf.2.1 i) f
    (fun i => by
      rw [hfroot]
      exact mul_nonneg (mul_nonneg (by norm_num) (hf.1 i)) (form_pos (P) B ((P).ne_zero i.val.val)).le)
    (fun i h => by
      rw [hfroot] at h
      rw [hcor]
      exact hf.2.2 i ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
        (form_pos (P) B ((P).ne_zero i.val.val)).ne')).resolve_left (by norm_num))) w
  have hdiff : v • y - y = rootInclusion H ξ (w • z) - rootInclusion H ξ z := by
    apply Subtype.ext
    change (v • y).val - y.val = (rootInclusion H ξ (w • z)).val - z.val
    rw [hv, hw]
    exact hz g
  have hform : form (P) B x (v • y) - form (P) B x y = f (w • z) - f z := by
    rw [← map_sub (form (P) B x) (v • y) y, hdiff]
    exact map_sub (form (P) B x) (rootInclusion H ξ (w • z)) (rootInclusion H ξ z)
  constructor
  · rw [distanceSq_expand,distanceSq_expand,form_invariant]
    linarith only [hform,hle]
  · intro h
    rw [distanceSq_expand,distanceSq_expand,form_invariant] at h
    have hwz := heq (by linarith only [hform,h])
    rw [hwz] at hdiff
    apply Subtype.ext
    have hh := congrArg (fun a : R => a.val) hdiff
    change (v • y).val - y.val = z.val - z.val at hh
    exact sub_eq_zero.mp (hh.trans (sub_self _))

end BGG.Weight.RootCosetSubsystemDistance