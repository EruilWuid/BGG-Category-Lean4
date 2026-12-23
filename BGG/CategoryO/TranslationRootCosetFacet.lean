import BGG.Weight.RootCosetSubsystemDistance
import BGG.Weight.CompatibleRootCoset
import BGG.CategoryO.TranslationIntegralFacet
import BGG.Verma.RootCosetSocle

/-! The key translation-weight exclusion for compatible weights on arbitrary integral faces. -/

noncomputable section

namespace BGG.TranslationRootCosetFacet

open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.Weight BGG.TranslationFunctors BGG.Verma BGG.Verma.FiniteSimpleRationalNorm
open RationalIntegralSubsystem RootCosetRationalPart RootCosetSubsystemDistance RationalWeylInvariantForm
open scoped Classical ModuleCat.Algebra
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat
  Verma.FiniteSimpleRationalNorm.cartanRat
attribute [local instance] simpleLieRingModule simpleLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "P" => rationalPairing H
local notation "ρ" => Center.rho H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

/-- The shifted target lies in the closure of the source face for the indicated integral base. -/
def InFace (lam mu : H →ₗ[K] K) (C : (system H (lam+ρ)).Base) : Prop :=
  (∀ i : C.support, ∃ n : ℕ, (lam+ρ) ((rootSystem H).coroot i.val.val) = (n : K)) ∧
  (∀ i : C.support, ∃ n : ℕ, (mu+ρ) ((rootSystem H).coroot i.val.val) = (n : K)) ∧
  ∀ i : C.support, (lam+ρ) ((rootSystem H).coroot i.val.val) = 0 →
    (mu+ρ) ((rootSystem H).coroot i.val.val) = 0

/-- Cast equality transports the original shifted face into the rational root space. -/
theorem rational_face (lam mu : H →ₗ[K] K) (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C)
    (x y : RootPairing.rootSpan (rootSystem H) ℚ)
    (hd : ∀ g : rootCosetStabilizer H (lam+ρ),
      (g.val.weightEquiv (lam+ρ) - (lam+ρ) = g.val.weightEquiv x.val - x.val) ∧
      (g.val.weightEquiv (mu+ρ) - (mu+ρ) = g.val.weightEquiv y.val - y.val)) :
    InSubsystemFace H (lam+ρ) C x y := by
  have hx (i : C.support) : algebraMap ℚ K ((P).coroot' i.val.val x) =
      (lam+ρ) ((rootSystem H).coroot i.val.val) :=
    (cast_coroot H x i.val.val).trans
      (coroot_eq_of_displacements H (lam+ρ) x.val (fun g => (hd g).1) i.val.val i.val.property).symm
  have hy (i : C.support) : algebraMap ℚ K ((P).coroot' i.val.val y) =
      (mu+ρ) ((rootSystem H).coroot i.val.val) :=
    (cast_coroot H y i.val.val).trans
      (coroot_eq_of_equal_displacements H (lam+ρ) (mu+ρ) y.val (fun g => (hd g).2)
        i.val.val i.val.property).symm
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨n,hn⟩ := hf.1 i
    have he : (P).coroot' i.val.val x = (n : ℚ) := FaithfulSMul.algebraMap_injective ℚ K (by
      rw [hx i,hn,map_natCast])
    rw [he]
    positivity
  · intro i
    obtain ⟨n,hn⟩ := hf.2.1 i
    have he : (P).coroot' i.val.val y = (n : ℚ) := FaithfulSMul.algebraMap_injective ℚ K (by
      rw [hy i,hn,map_natCast])
    rw [he]
    positivity
  · intro i hi
    have h0 := hx i
    rw [hi,map_zero] at h0
    exact FaithfulSMul.algebraMap_injective ℚ K (by rw [hy i,hf.2.2 i h0.symm,map_zero])

/-- The only occurring displacement carrying the source into the target linkage class
is the prescribed extremal displacement. -/
theorem key (B : (P).Base) (lam mu θ : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (system H (lam+ρ)).Base)
    (hf : InFace H Δ lam mu C)
    (hθ : weightCharacter (M:=SimpleQuotient H Δ (representative H Δ lam mu h)) θ ≠ 0)
    (g : rootCosetStabilizer H (lam+ρ)) (hg : lam+θ = Center.dotAction H Δ g.val mu) :
    θ = mu-lam := by
  let η := representative H Δ lam mu h
  have hd := representative_dominant H Δ lam mu h
  obtain ⟨x,y,hyx,hxy⟩ := exists_shifted_rationalParts H Δ lam mu h
  obtain ⟨ht,hbound⟩ := simple_weight_norm_le H Δ B η θ hd hθ
  let z := rationalWeight H Δ θ ht
  let a := (Center.exists_dominantIntegral_in_weyl_orbit H Δ h).choose
  obtain ⟨b,hb⟩ := rational_weyl_lift H Δ a
  have hb' : b • (y-x) = rationalWeight H Δ η (Center.integralWeight_of_dominantIntegral H Δ hd) := by
    apply Subtype.ext
    rw [hb, show (y-x).val = mu-lam from hyx]
    rfl
  let g' : Center.simpleReflectionGroup H Δ := ⟨g.val, by
    rw [Center.simpleReflectionGroup_eq_weylGroup]
    exact g.property.1⟩
  obtain ⟨v,hv⟩ := rational_weyl_lift H Δ g'
  have hgy := (hxy g).2
  have he : x+z = v • y := by
    apply Subtype.ext
    rw [hv]
    change x.val + θ = g.val.weightEquiv y.val
    change lam+θ = g.val.weightEquiv (mu+ρ) - ρ at hg
    change y.val - x.val = mu-lam at hyx
    have hy' : y.val = x.val+(mu-lam) := by rw [← hyx]; abel
    calc
      x.val + θ = y.val + ((lam+θ)+ρ-(mu+ρ)) := by
        rw [hy']
        abel
      _ = y.val + (g.val.weightEquiv (mu+ρ)-(mu+ρ)) := by rw [hg]; abel
      _ = g.val.weightEquiv y.val := by rw [hgy]; abel
  have hp : form (P) B z z ≤ form (P) B (y-x) (y-x) := by
    rw [← form_invariant (P) B b (y-x) (y-x),hb']
    exact hbound
  obtain ⟨hle,heq⟩ := RootCosetSubsystemDistance.orbit_distance H (lam+ρ) B C x y
    (rational_face H Δ lam mu C hf x y hxy) g v hv
  have hs : v • y-x = z := by rw [← he]; abel
  have hle' : RationalWeylDistance.distanceSq (P) B x (v • y) ≤
      RationalWeylDistance.distanceSq (P) B x y := by
    unfold RationalWeylDistance.distanceSq
    rwa [hs]
  have hfix := heq (le_antisymm hle' hle)
  rw [hfix] at he
  have hz : z = y-x := by rw [← he]; abel
  exact (congrArg Subtype.val hz).trans hyx

end BGG.TranslationRootCosetFacet