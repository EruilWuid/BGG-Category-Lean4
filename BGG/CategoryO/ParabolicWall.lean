import BGG.Weight.OppositeBase
import BGG.Verma.IntegralWeylLabels
import BGG.CategoryO.TranslationRootCosetCompatibleWall
import BGG.CategoryO.TranslationRootCosetWallInvariance

/-! The negative base of the integral subsystem defines the relative
antidominant chamber. Its simple walls give exactly the reflection
pairs used to match the parabolic Bruhat graph. -/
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

open CategoryTheory CategoryTheory.Limits CategoryO TranslationFunctors TranslationRootCosetFacet
open Weight.RationalIntegralSubsystem TranslationRootCosetUpperClosure TranslationRootCosetSingleWall
open Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
attribute [local instance] RationalIntegralSubsystem.integralAnisotropic
local notation "subsys" => system H (lam + Center.rho H Δ)
local notation "g" => lift H Δ lam
local notation "wt" => weight H Δ lam
local notation "lt₀" => TranslationRootCosetUpperClosure.label H Δ lam
local notation "B₀" => RationalRootBaseTransport.base (rootSystem H) Δ


def chamber : (subsys).Base := RationalRootBaseTransport.base (P) (opposite (P) (B))

local notation "D" => chamber H Δ lam

def wallIndex : (B).support ≃ (D).support := oppositeLabel (P) (B)

local notation "j" => wallIndex H Δ lam

theorem chamber_positive (hr : reg lam) (i : (D).support) :
    ∃ n : ℕ, 0 < n ∧ (ξ) ((Φ).coroot i.val.val) = (n:K) := by
  obtain ⟨k,rfl⟩ := (j).surjective i
  apply (shiftedRegularAntidominant_positive_value_iff H Δ lam hr _).mpr
  change ¬ (B).IsPos ((P).reflectionPerm k k)
  exact (simple_isPos_iff (P) (B) ((B).isPos_of_mem_support k.property) k).not.mpr (not_not.mpr rfl)

theorem wall_lift (i : (B).support) :
    g (RootWords.simple (P) (B) i) = reflection H Δ lam (D) (j i) := by
  rw [← opposite_simple (P) (B) i]
  exact Subtype.ext (lift_reflection H Δ lam (oppositeLabel (P) (B) i).val)

structure Wall (i : (B).support) where
  target : Wt
  integral : Center.IntegralWeight H Δ (target-lam)
  face : InFace H Δ lam target (D)
  onWall : (target+ρ) ((Φ).coroot (j i).val.val) = 0
  unique : ∀ k : (D).support, (target+ρ) ((Φ).coroot k.val.val)=0 → k=j i

theorem has_wall (hr : reg lam) (i : (B).support) :
    Nonempty (Wall H Δ lam i) := by
  obtain ⟨μ,h,hf,h₀,hu⟩ := exists_compatible_target H Δ lam (D) (chamber_positive H Δ lam hr) (j i)
  exact ⟨⟨μ,h,hf,h₀,hu⟩⟩

theorem wall_fiber (i : (B).support) (c : Wall H Δ lam i) (x y : W) :
    dot (g y).val c.target = dot (g x).val c.target ↔
      y = x ∨ y = x * RootWords.simple (P) (B) i := by
  rw [fiber_iff H Δ lam c.target c.integral (D) c.face (j i) c.onWall c.unique,← wall_lift,
    ← lift_mul,(lift_injective H Δ lam).eq_iff,(lift_injective H Δ lam).eq_iff]

end BGG.GabberJoseph
