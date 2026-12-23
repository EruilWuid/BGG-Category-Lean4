import BGG.Weight.IntegralSimpleSigns
import BGG.Verma.DominantRootCoset

/-! The equivalence of the three tests for each extremal direction in §3.5. -/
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
local notation "c" => RootPairing.coroot (Φ)
local notation "leW" => WeightLE (k := K) (fun i : Δ.support => RootPairing.root (Φ) i)
variable (lam : H →ₗ[K] K)
local notation "I" => {a : H.root // IntegralRoot H lam a}
local notation "B" => integralAmbientBase H Δ lam
local notation "P" => integralRootPairing H lam
local notation "dot" => Center.dotAction H Δ
local notation "s" => RootPairing.Equiv.reflection (Φ)

theorem integral_dot_descent (a : H.root) (ha : Δ.IsPos a) (n : ℕ)
    (h : (lam+ρ) (c a) = (n:K)) : leW (dot (s a) lam) lam := by
  apply Verma.weightLE_of_sub_eq_nat_root H Δ a ha n
  rw [Verma.rootDotWeight_eq,h,sub_sub_cancel]

theorem integral_dot_ascent (a : H.root) (ha : Δ.IsPos a) (n : ℕ)
    (h : (lam+ρ) (c a) = -(n:K)) : leW lam (dot (s a) lam) := by
  apply Verma.weightLE_of_sub_eq_nat_root H Δ a ha n
  rw [Verma.rootDotWeight_eq,h]
  module

theorem shifted_zero_of_fixed (a : H.root) (he : dot (s a) lam = lam) :
    (lam+ρ) (c a) = 0 := by
  rw [Verma.rootDotWeight_eq,sub_eq_self] at he
  exact (smul_eq_zero.mp he).resolve_right ((Φ).ne_zero a)

theorem antidominant_iff_le_simple :
    ShiftedAntidominant H Δ lam ↔ ∀ i ∈ (B).support, leW lam (dot (s i.val) lam) := by
  rw [antidominant_iff_simple_nonpos]
  constructor
  · intro h i hi
    obtain ⟨n,hn⟩ := h i hi
    exact integral_dot_ascent H Δ lam _
      ((integralAmbientBase_isPos_iff H Δ lam i).mp ((B).isPos_of_mem_support hi)) n hn
  · intro h i hi
    obtain ⟨z,hz⟩ := (integral_add_rho H Δ lam i.val).mpr i.property
    have hle : z ≤ 0 := by
      by_contra! hn
      have hp := (integralAmbientBase_isPos_iff H Δ lam i).mp ((B).isPos_of_mem_support hi)
      have hh := integral_dot_descent H Δ lam _ hp z.toNat
        (by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg hn.le])
      have he := shifted_zero_of_fixed H Δ lam i.val
        (weightLE_antisymm Δ.linearIndepOn_root hh (h i hi))
      exact (Int.cast_ne_zero.mpr hn.ne') (hz.symm.trans he)
    exact ⟨(-z).toNat,by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg,neg_neg]⟩

theorem dominant_iff_ge_simple :
    Verma.ShiftedDominant H Δ lam ↔ ∀ i ∈ (B).support, leW (dot (s i.val) lam) lam := by
  rw [dominant_iff_simple_nonneg]
  constructor
  · intro h i hi
    obtain ⟨n,hn⟩ := h i hi
    exact integral_dot_descent H Δ lam _
      ((integralAmbientBase_isPos_iff H Δ lam i).mp ((B).isPos_of_mem_support hi)) n hn
  · intro h i hi
    obtain ⟨z,hz⟩ := (integral_add_rho H Δ lam i.val).mpr i.property
    have hle : 0 ≤ z := by
      by_contra! hn
      have hp := (integralAmbientBase_isPos_iff H Δ lam i).mp ((B).isPos_of_mem_support hi)
      have hh := integral_dot_ascent H Δ lam _ hp (-z).toNat
        (by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg,neg_neg])
      have he := shifted_zero_of_fixed H Δ lam i.val
        (weightLE_antisymm Δ.linearIndepOn_root (h i hi) hh)
      exact (Int.cast_ne_zero.mpr hn.ne) (hz.symm.trans he)
    exact ⟨z.toNat,by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg hle]⟩

private theorem le_of_verma_embedding {μ ν : Wt} (he : Verma.Embeds H Δ μ ν) : leW μ ν := by
  obtain ⟨f,hf⟩ := he
  exact Verma.highestWeight_le_of_hom_ne_zero H Δ f (fun hz => Verma.generator_ne_zero H Δ μ
    (hf (by rw [hz]; rfl)))

theorem dominant_iff_greatest :
    Verma.ShiftedDominant H Δ lam ↔
    ∀ g ∈ rootCosetStabilizer H lam, leW (dot g lam) lam := by
  constructor
  · exact fun hd g hg => le_of_verma_embedding H Δ
      (Verma.embeds_dominant_rootCosetStabilizer_orbit H Δ lam hd g hg)
  · intro h
    apply (dominant_iff_ge_simple H Δ lam).mpr
    exact fun i _ => h _ (integralReflection_mem_rootCosetStabilizer H lam i.val i.property)

/-- Reflection of the shifted origin interchanges the two signs. -/
theorem dominant_of_antidominant (h : ShiftedAntidominant H Δ lam) :
    Verma.ShiftedDominant H Δ (-(lam+ρ)-ρ) := by
  intro a ha z hz he
  rw [sub_add_cancel,LinearMap.neg_apply] at he
  apply h a ha (-z).toNat (by omega)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg,← he,neg_neg]

theorem antidominant_iff_least :
    ShiftedAntidominant H Δ lam ↔
    ∀ g ∈ rootCosetStabilizer H lam, leW lam (dot g lam) := by
  constructor
  · intro ha g hg
    have hg' : g ∈ rootCosetStabilizer H (lam+ρ) := by
      rw [rootCosetStabilizer_add_rho]
      exact hg
    have hg'' : g ∈ rootCosetStabilizer H (-(lam+ρ)-ρ) := by
      rw [← rootCosetStabilizer_add_rho H Δ (-(lam+ρ)-ρ),sub_add_cancel]
      refine ⟨hg'.1,?_⟩
      rw [map_neg,show -g.weightEquiv (lam+ρ) - -(lam+ρ) =
        -(g.weightEquiv (lam+ρ) - (lam+ρ)) by abel]
      exact (rootLattice H).neg_mem hg'.2
    obtain ⟨p,hp⟩ := (dominant_iff_greatest H Δ _).mp
      (dominant_of_antidominant H Δ lam ha) g hg''
    refine ⟨p,?_⟩
    rw [← hp]
    simp only [Center.dotAction,sub_add_cancel,map_neg]
    abel
  · intro h
    apply (antidominant_iff_le_simple H Δ lam).mpr
    exact fun i _ => h _ (integralReflection_mem_rootCosetStabilizer H lam i.val i.property)

end BGG.Weight
