import BGG.Verma.IntegralWeylLabels

/-! Reflection chains below parabolic labels stay parabolic.
The proof identifies each step with an actual strong-linkage reflection,
including for nonintegral regular antidominant weights. -/
set_option Elab.async false
noncomputable section
namespace BGG.GabberJoseph
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular Weight
open Jantzen.Deformation RootWords RootWords.Parabolic
open scoped Classical
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "Wt" => H →ₗ[K] K
local notation "ξ" => lam + Center.rho H Δ
local notation "Φ" => rootSystem H
local notation "P" => integralRootPairing H (lam + Center.rho H Δ)
local notation "B" => integralAmbientBase H Δ (lam + Center.rho H Δ)
local notation "A" => {a : H.root // IntegralRoot H (lam + Center.rho H Δ) a}
local notation "W" => RootPairing.weylGroup (integralRootPairing H (lam + Center.rho H Δ))
local notation "G" => rootCosetStabilizer H (lam + Center.rho H Δ)
local notation "χ" => Center.centralCharacter H Δ
local notation "dot" => Center.dotAction H Δ
local notation "σ" => RootPairing.weylGroupToPerm (integralRootPairing H (lam + Center.rho H Δ))
local notation "t" => RootPairing.weylGroup.ofIdx (integralRootPairing H (lam + Center.rho H Δ))
local notation "reg" => ShiftedRegularAntidominant H Δ
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable (I : Finset (integralAmbientBase H Δ (lam + Center.rho H Δ)).support)
local notation "WI" => Parabolic.subgroup (P) (B) I
local notation "ℓ" => Parabolic.rank (P) (B) I
local notation "g" => lift H Δ lam
local notation "wt" => weight H Δ lam
local notation "edge" => Parabolic.Cover (P) (B) I
local notation "step" => Parabolic.Step (P) (B) I
local notation "below" => Parabolic.Below (P) (B) I
local notation "wI" => longestLabel (P) (B) I
local notation "s" => Parabolic.generator (P) (B) I
local notation "V" => Verma.Space H Δ
local notation "SL" => Verma.StrongLinkage H Δ
local notation "ST" => Verma.StrongLinkageStep H Δ
variable (hr : ShiftedRegularAntidominant H Δ lam)

include hr

theorem step_to_link {x y : WI} (he : step x y) : ST (wt x.val) (wt y.val) := by
  obtain ⟨a,ha,hy,hx⟩ := he
  have hn : ¬ (B).IsPos (σ y.val⁻¹ a) := by
    rw [hy,reflection_changes]
    exact not_not.mpr hx
  obtain ⟨k,hk,hval⟩ := (positive_iff H Δ lam hr y.val a).mpr hn
  refine ⟨a.val,(integralAmbientBase_isPos_iff H Δ (ξ) a).mp ha,k,hk,hval,?_⟩
  have hz : t a*y.val = x.val := by rw [hy,← mul_assoc,reflection_square,one_mul]
  have h := reflected_weight H Δ lam a y.val
  rw [hz,hval] at h
  exact h

theorem link_to_step {z : Wt} {y : WI} (he : ST z (wt y.val)) :
    ∃ x : WI, wt x.val = z ∧ step x y := by
  obtain ⟨a,ha,k,hk,hval,rfl⟩ := he
  have hi : IntegralRoot H (ξ) a :=
    (integralRoot_iff_of_sub_mem_rootLattice H (ξ) _ (weight_lattice H Δ lam y.val) a).mp
      ⟨(k:ℤ),by simpa using hval⟩
  let b : A := ⟨a,hi⟩
  have hp := (integralAmbientBase_isPos_iff H Δ (ξ) b).mpr ha
  have hn := (positive_iff H Δ lam hr y.val b).mp ⟨k,hk,hval⟩
  let x : WI := ⟨t b * y.val,reflection_mem (P) (B) I b hp y hn⟩
  refine ⟨x,?_,b,hp,?_,?_⟩
  · have h := reflected_weight H Δ lam b y.val
    rw [show (wt y.val + ρ) ((Φ).coroot b.val) = (k:K) from hval] at h
    exact h
  · change y.val = t b * (t b * y.val)
    rw [← mul_assoc,reflection_square,one_mul]
  · exact (reflection_changes (P) (B) b y.val).mpr hn

theorem below_link {x y : WI} (h : below x y) : SL (wt x.val) (wt y.val) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail (step_to_link H Δ lam I hr he)

theorem link_below {z u : Wt} (h : SL z u) :
    ∀ y : WI, u = wt y.val → ∃ x : WI, wt x.val = z ∧ below x y := by
  induction h with
  | refl => exact fun y he => ⟨y,he.symm,.refl⟩
  | tail _ hs ih =>
    intro y he
    rw [he] at hs
    obtain ⟨a,ha,hstep⟩ := link_to_step H Δ lam I hr hs
    obtain ⟨x,hx,hxa⟩ := ih a ha.symm
    exact ⟨x,hx,hxa.tail hstep⟩

theorem factors (z : Wt) (y : WI) :
    0 < characterMultiplicity H Δ (Verma.isInCategoryO H Δ (wt y.val)) z ↔
      ∃ x : WI, wt x.val = z ∧ below x y := by
  rw [Verma.characterMultiplicity_pos_iff_strongLinkage]
  exact ⟨fun h => link_below H Δ lam I hr h y rfl,by
    rintro ⟨x,rfl,h⟩
    exact below_link H Δ lam I hr h⟩

theorem embed_top (x : WI) : Verma.Embeds H Δ (wt x.val) (wt (wI).val) :=
  Verma.strongLinkage_embeds H Δ (below_link H Δ lam I hr (below_longest (P) (B) I x))

theorem distinct {x y : WI} (h : x ≠ y) : wt x.val ≠ wt y.val :=
  fun he => h (Subtype.ext (weight_injective H Δ lam hr he))

end BGG.GabberJoseph
