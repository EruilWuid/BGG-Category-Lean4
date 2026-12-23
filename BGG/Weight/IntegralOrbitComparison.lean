import BGG.Weight.IntegralDotOrbit

/-! Conjugate stabilizers and equipotent integral dot orbits inside a full Weyl dot orbit. -/
set_option Elab.async false
noncomputable section
namespace BGG.Weight
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
local notation "Φ" => rootSystem H
local notation "ρ" => Center.rho H Δ
local notation "leW" => WeightLE (k := K) (fun i : Δ.support => RootPairing.root (Φ) i)
variable (lam : H →ₗ[K] K)
local notation "I" => {a : H.root // IntegralRoot H lam a}
local notation "B" => integralAmbientBase H Δ lam
local notation "P" => integralRootPairing H lam
local notation "dot" => Center.dotAction H Δ
local notation "s" => RootPairing.Equiv.reflection (Φ)
local notation "W" => RootPairing.weylGroup (Φ)
local notation "St" => rootCosetStabilizer H
local notation "q" => rootCosetOf H

theorem dot_preserves_coset_equality (g : (Φ).Aut) (η : Wt) :
    q (dot g η) = q (dot g lam) ↔ q η = q lam := by
  have h : dot g η - dot g lam = g.weightEquiv (η-lam) := by
    simp only [Center.dotAction,map_add,map_sub]
    abel
  rw [rootCosetOf_eq_iff,rootCosetOf_eq_iff,h,rootLattice_weightEquiv_mem_iff]

/-- Conjugation by a Weyl element transports the integral stabilizer. -/
theorem stabilizer_conjugate (g : W) (a : (Φ).Aut) :
    g.val * a * g.val⁻¹ ∈ St (dot g.val lam) ↔ a ∈ St lam := by
  rw [stabilizer_dot_iff,stabilizer_dot_iff]
  have hw : g.val * a * g.val⁻¹ ∈ (Φ).weylGroup ↔ a ∈ (Φ).weylGroup := by
    constructor
    · intro h
      have hh := (Φ).weylGroup.mul_mem ((Φ).weylGroup.inv_mem g.property)
        ((Φ).weylGroup.mul_mem h g.property)
      simpa only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] using hh
    · exact fun h => (Φ).weylGroup.mul_mem ((Φ).weylGroup.mul_mem g.property h)
        ((Φ).weylGroup.inv_mem g.property)
  have he : dot (g.val * a * g.val⁻¹) (dot g.val lam) = dot g.val (dot a lam) := by
    rw [← Center.dotAction_mul,inv_mul_cancel_right,Center.dotAction_mul]
  rw [hw,he,dot_preserves_coset_equality]

theorem dot_mem_translated (g : W) (η : Wt) (h : η ∈ integralDotOrbit H Δ lam) :
    dot g.val η ∈ integralDotOrbit H Δ (dot g.val lam) := by
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨_,(stabilizer_conjugate H Δ lam g a).mpr ha,?_⟩
  rw [← Center.dotAction_mul,inv_mul_cancel_right,Center.dotAction_mul]

def integralOrbitEquiv (g : W) :
    integralDotOrbit H Δ lam ≃ integralDotOrbit H Δ (dot g.val lam) where
  toFun η := ⟨dot g.val η.val,dot_mem_translated H Δ lam g _ η.property⟩
  invFun η := ⟨dot (g⁻¹).val η.val,by
    have hm := dot_mem_translated H Δ (dot g.val lam) (g⁻¹) _ η.property
    rw [orbit_inverse] at hm
    exact hm⟩
  left_inv η := Subtype.ext (orbit_inverse H Δ g η.val)
  right_inv η := Subtype.ext (by
    change dot g.val (dot (g⁻¹).val η.val) = η.val
    rw [← Center.dotAction_mul,Subgroup.coe_inv,mul_inv_cancel,Center.dotAction_one])

theorem integralOrbit_card (g : W) :
    Nat.card (integralDotOrbit H Δ lam) = Nat.card (integralDotOrbit H Δ (dot g.val lam)) :=
  Nat.card_congr (integralOrbitEquiv H Δ lam g)

end BGG.Weight
