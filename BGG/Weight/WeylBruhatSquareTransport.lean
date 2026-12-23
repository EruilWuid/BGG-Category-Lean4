import BGG.Weight.DotBruhat

noncomputable section
namespace BGG.Weight
open Module LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
-- Weyl elements refer to the given root system.
local notation "σ" => RootPairing.weylGroupToPerm (rootSystem H)
local notation "s" => RootPairing.weylGroup.ofIdx (rootSystem H)

theorem square_transport (u v : (rootSystem H).weylGroup) (i : Δ.support) (β : H.root)
    (hp : Δ.IsPos β) (hne : β ≠ i.val) (hv : v = s β * (weylSimple H Δ i * u))
    (he : weylLength H Δ v = weylLength H Δ u) :
    Δ.IsPos (σ (weylSimple H Δ i) β) ∧
    s (σ (weylSimple H Δ i) β) * u = weylSimple H Δ i * v ∧
    (weylLength H Δ (weylSimple H Δ i * u) + 1 = weylLength H Δ u ↔
     weylLength H Δ (weylSimple H Δ i * v) = weylLength H Δ v + 1) := by
  let a := weylSimple H Δ i
  let γ := σ a β
  have hg : Δ.IsPos γ := hp.reflectionPerm i.property hne
  have hai : a⁻¹ = a := weylSimple_inv H Δ i
  have hab : s β * v = a * u := by
    rw [hv, ← mul_assoc, weylReflection_mul_self, one_mul]
  have hgu : s γ * u = a * v := by
    rw [hv, show s γ = a * s β * a⁻¹ from weyl_reflection_conjugate H a β, hai]
    simp only [mul_assoc, a]
  have hgv : s γ * (a * v) = u := by
    rw [← hgu, ← mul_assoc, weylReflection_mul_self, one_mul]
  have hsign : σ (a*v)⁻¹ γ = σ v⁻¹ β := by
    change σ (a*v)⁻¹ (σ a β) = _
    rw [mul_inv_rev, map_mul, map_inv]
    simp
  have hdir : weylLength H Δ (a*u) < weylLength H Δ v ↔
      weylLength H Δ u < weylLength H Δ (a*v) := by
    rw [← hab, weylLength_reflection_mul_lt_iff H Δ v β hp, ← hgv,
      weylLength_reflection_mul_lt_iff H Δ (a*v) γ hg, hsign]
  refine ⟨hg,hgu,?_⟩
  have hu := weylLength_simple_mul H Δ u i
  have hv' := weylLength_simple_mul H Δ v i
  change weylLength H Δ (a*u) = _ ∨ weylLength H Δ (a*u) + 1 = _ at hu
  change weylLength H Δ (a*v) = _ ∨ weylLength H Δ (a*v) + 1 = _ at hv'
  change weylLength H Δ (a*u) + 1 = _ ↔ weylLength H Δ (a*v) = _
  omega

end BGG.Weight
