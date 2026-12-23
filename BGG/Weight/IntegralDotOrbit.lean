import BGG.Weight.IntegralOrbitExtrema

/-! Integral dot orbits, extremal representatives and comparison of fibres in §3.5. -/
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

/-- The orbit under the unshifted root-coset stabilizer. -/
def integralDotOrbit : Set (Wt) := {η | ∃ g ∈ St lam, dot g lam = η}

theorem self_in_orbit : lam ∈ integralDotOrbit H Δ lam :=
  ⟨1,(St lam).one_mem,Center.dotAction_one H Δ _⟩

theorem integralDotOrbit_finite : (integralDotOrbit H Δ lam).Finite := by
  let := Center.rootAutomorphism_finite (Φ)
  exact (Set.finite_range (fun g : St lam => dot g.val lam)).subset
    (fun _ ⟨g,hg,he⟩ => ⟨⟨g,hg⟩,he⟩)

theorem stabilizer_dot_iff (g : (Φ).Aut) :
    g ∈ St lam ↔ g ∈ (Φ).weylGroup ∧ q (dot g lam) = q lam := by
  rw [← rootCosetStabilizer_add_rho H Δ lam,mem_rootCosetStabilizer_iff,
    rootCosetOf_eq_iff,Center.dotAction,sub_sub]
  rw [add_comm (ρ) lam]

theorem orbit_coset_iff (η : Wt) :
    η ∈ integralDotOrbit H Δ lam ↔ (∃ g : W, dot g.val lam = η) ∧ q η = q lam := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨⟨⟨g,hg.1⟩,rfl⟩,((stabilizer_dot_iff H Δ lam g).mp hg).2⟩
  · rintro ⟨⟨g,rfl⟩,he⟩
    exact ⟨g.val,(stabilizer_dot_iff H Δ lam g.val).mpr ⟨g.property,he⟩,rfl⟩

theorem orbit_inverse (g : W) (η : Wt) :
    dot (g⁻¹).val (dot g.val η) = η := by
  rw [← Center.dotAction_mul,Subgroup.coe_inv,inv_mul_cancel,Center.dotAction_one]

theorem orbit_eq_of_mem (η : Wt) (h : η ∈ integralDotOrbit H Δ lam) :
    integralDotOrbit H Δ η = integralDotOrbit H Δ lam := by
  obtain ⟨⟨g,rfl⟩,hq⟩ := (orbit_coset_iff H Δ lam η).mp h
  ext ν
  rw [orbit_coset_iff,orbit_coset_iff,hq]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a*g,Center.dotAction_mul H Δ _ _ _⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a*g⁻¹,by rw [Subgroup.coe_mul,Center.dotAction_mul,orbit_inverse]⟩

theorem greatest_iff_dominant :
    (∀ η ∈ integralDotOrbit H Δ lam, leW η lam) ↔ Verma.ShiftedDominant H Δ lam := by
  rw [dominant_iff_greatest]
  exact ⟨fun h g hg => h _ ⟨g,hg,rfl⟩,by rintro h _ ⟨g,hg,rfl⟩; exact h g hg⟩

theorem least_iff_antidominant :
    (∀ η ∈ integralDotOrbit H Δ lam, leW lam η) ↔ ShiftedAntidominant H Δ lam := by
  rw [antidominant_iff_least]
  exact ⟨fun h g hg => h _ ⟨g,hg,rfl⟩,by rintro h _ ⟨g,hg,rfl⟩; exact h g hg⟩

theorem unique_dominant :
    ∃! η, η ∈ integralDotOrbit H Δ lam ∧ Verma.ShiftedDominant H Δ η := by
  let := rootWeightOrder Δ
  obtain ⟨η,hη,hmax⟩ := (integralDotOrbit_finite H Δ lam).exists_maximal ⟨lam,self_in_orbit H Δ lam⟩
  have hd : Verma.ShiftedDominant H Δ η := by
    apply (dominant_iff_ge_simple H Δ η).mpr
    intro i hi'
    have hi : dot (s i.val) η ∈ integralDotOrbit H Δ lam := by
      rw [← orbit_eq_of_mem H Δ lam η hη]
      exact ⟨_,integralReflection_mem_rootCosetStabilizer H η _ i.property,rfl⟩
    by_cases hle : η ≤ dot (s i.val) η
    · exact hmax hi hle
    obtain ⟨z,hz⟩ := (integral_add_rho H Δ η i.val).mpr i.property
    have hp := (integralAmbientBase_isPos_iff H Δ η i).mp
      ((integralAmbientBase H Δ η).isPos_of_mem_support hi')
    rcases le_total 0 z with h|h
    · exact integral_dot_descent H Δ η _ hp z.toNat
        (by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg h])
    · exact (hle (integral_dot_ascent H Δ η _ hp (-z).toNat
        (by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg,neg_neg]))).elim
  refine ⟨η,⟨hη,hd⟩,?_⟩
  rintro ν ⟨hν,hd'⟩
  exact le_antisymm ((greatest_iff_dominant H Δ η).mpr hd ν
    ((orbit_eq_of_mem H Δ lam η hη).symm ▸ hν))
    ((greatest_iff_dominant H Δ ν).mpr hd' η ((orbit_eq_of_mem H Δ lam ν hν).symm ▸ hη))

theorem unique_antidominant :
    ∃! η, η ∈ integralDotOrbit H Δ lam ∧ ShiftedAntidominant H Δ η := by
  let := rootWeightOrder Δ
  obtain ⟨η,hη,hmin⟩ := (integralDotOrbit_finite H Δ lam).exists_minimal ⟨lam,self_in_orbit H Δ lam⟩
  have hd : ShiftedAntidominant H Δ η := by
    apply (antidominant_iff_le_simple H Δ η).mpr
    intro i hi'
    have hi : dot (s i.val) η ∈ integralDotOrbit H Δ lam := by
      rw [← orbit_eq_of_mem H Δ lam η hη]
      exact ⟨_,integralReflection_mem_rootCosetStabilizer H η _ i.property,rfl⟩
    obtain ⟨z,hz⟩ := (integral_add_rho H Δ η i.val).mpr i.property
    have hp := (integralAmbientBase_isPos_iff H Δ η i).mp
      ((integralAmbientBase H Δ η).isPos_of_mem_support hi')
    rcases le_total 0 z with h|h
    · exact hmin hi (integral_dot_descent H Δ η _ hp z.toNat
        (by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg h]))
    · exact integral_dot_ascent H Δ η _ hp (-z).toNat
        (by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg,neg_neg])
  refine ⟨η,⟨hη,hd⟩,?_⟩
  rintro ν ⟨hν,hd'⟩
  exact le_antisymm ((least_iff_antidominant H Δ ν).mpr hd' η
    ((orbit_eq_of_mem H Δ lam ν hν).symm ▸ hη))
    ((least_iff_antidominant H Δ η).mpr hd ν ((orbit_eq_of_mem H Δ lam η hη).symm ▸ hν))

end BGG.Weight
