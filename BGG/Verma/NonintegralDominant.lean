import BGG.Weight.IntegralRootBase
import BGG.Weight.RootPairingWords
import BGG.Verma.RootEmbeddingDensity

/-! Genuine Verma embeddings on integral-reflection orbits of arbitrary dominant weights. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Weight BGG.Lie.RootTriangular
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Humphreys 3.5 dominance: no positive coroot has a negative integral shifted value. -/
def ShiftedDominant (lam : H →ₗ[K] K) : Prop :=
  ∀ a : H.root, Δ.IsPos a → ∀ z : ℤ, z < 0 →
    (lam + Center.rho H Δ) ((rootSystem H).coroot a) ≠ (z : K)

/-- On its actual positive integral roots, a dominant shifted weight has natural values. -/
theorem shiftedDominant_integral_coroot (lam : H →ₗ[K] K) (hlam : ShiftedDominant H Δ lam)
    (a : {a : H.root // IntegralRoot H (lam + Center.rho H Δ) a})
    (ha : (integralAmbientBase H Δ (lam + Center.rho H Δ)).IsPos a) :
    ∃ n : ℕ, (integralRootPairing H (lam + Center.rho H Δ)).coroot' a
      (lam + Center.rho H Δ) = (n : K) := by
  obtain ⟨z,hz⟩ := a.property
  have hp := (integralAmbientBase_isPos_iff H Δ (lam + Center.rho H Δ) a).mp ha
  have hn : 0 ≤ z := by
    by_contra! hneg
    exact hlam a hp z hneg hz
  refine ⟨z.toNat, ?_⟩
  change (lam + Center.rho H Δ) ((rootSystem H).coroot a.val) = _
  rw [hz, ← Int.toNat_of_nonneg hn]
  norm_cast

/-- Every actual Weyl element of the integral root pairing yields a Verma embedding. -/
theorem embeds_integral_subsystem_orbit (lam : H →ₗ[K] K) (hlam : ShiftedDominant H Δ lam)
    (w : (integralRootPairing H (lam + Center.rho H Δ)).weylGroup) :
    Embeds H Δ (w • (lam + Center.rho H Δ) - Center.rho H Δ) lam := by
  let ξ := lam + Center.rho H Δ
  let P := integralRootPairing H ξ
  let B := integralAmbientBase H Δ ξ
  let R (u v : H →ₗ[K] K) := Embeds H Δ (u - Center.rho H Δ) (v - Center.rho H Δ)
  have hr := BGG.RootWords.dominant_orbit_relation P B ξ
    (shiftedDominant_integral_coroot H Δ lam hlam) R
    (fun y => Embeds.refl H Δ _) (fun h₁ h₂ => Embeds.trans H Δ h₁ h₂) (by
      intro y a ha n hn
      have hp := (integralAmbientBase_isPos_iff H Δ ξ a).mp ha
      have he : (y - Center.rho H Δ + Center.rho H Δ) ((rootSystem H).coroot a.val) =
          (n : K) := by
        simpa [P, integralRootPairing, RootPairing.coroot'] using hn
      have hs := embeds_positive_root H Δ (y - Center.rho H Δ) a.val hp n he
      change Embeds H Δ (P.reflection a y - Center.rho H Δ) (y - Center.rho H Δ)
      rw [RootPairing.reflection_apply,hn]
      have hdiff : y - (n : K) • P.root a - Center.rho H Δ =
          y - Center.rho H Δ - (n : K) • (rootSystem H).root a.val := by
        change y - (n : K) • (rootSystem H).root a.val - Center.rho H Δ = _
        abel
      rw [hdiff]
      exact hs) w
  simpa only [R,ξ,add_sub_cancel_right] using hr

/-- Every ambient integral-reflection product has the same weight action as a subsystem Weyl element. -/
theorem integralReflectionGroup_weight_action (ξ : H →ₗ[K] K)
    (g : (rootSystem H).Aut) (hg : g ∈ integralReflectionGroup H ξ) :
    ∃ w : (integralRootPairing H ξ).weylGroup, w.val.weightEquiv = g.weightEquiv := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    refine ⟨RootPairing.weylGroup.ofIdx (integralRootPairing H ξ) a, ?_⟩
    ext y
    rfl
  | one => exact ⟨1,rfl⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨u,hu⟩ := ihx
    obtain ⟨v,hv⟩ := ihy
    refine ⟨u*v, ?_⟩
    change RootPairing.Equiv.weightHom (integralRootPairing H ξ) (u.val * v.val) =
      RootPairing.Equiv.weightHom (rootSystem H) (x * y)
    simp only [map_mul,RootPairing.Equiv.weightHom_apply]
    rw [hu,hv]
  | inv x hx ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u⁻¹, ?_⟩
    simp only [Subgroup.coe_inv,RootPairing.Equiv.weightEquiv_inv]
    rw [hu]

/-- Arbitrary dominant weights admit actual Verma embeddings along their integral-reflection orbit. -/
theorem embeds_dominant_integralReflection_orbit (lam : H →ₗ[K] K)
    (hlam : ShiftedDominant H Δ lam) (g : (rootSystem H).Aut)
    (hg : g ∈ integralReflectionGroup H (lam + Center.rho H Δ)) :
    Embeds H Δ (Center.dotAction H Δ g lam) lam := by
  obtain ⟨w,hw⟩ := integralReflectionGroup_weight_action H (lam + Center.rho H Δ) g hg
  have he := embeds_integral_subsystem_orbit H Δ lam hlam w
  change Embeds H Δ (w.val.weightEquiv (lam + Center.rho H Δ) - Center.rho H Δ) lam at he
  rw [hw] at he
  exact he

end BGG.Verma
