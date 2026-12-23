import BGG.CategoryO.TranslationRootCosetUpperClosure
import BGG.Weight.RationalWeylChambers

/-! The surviving source weight in a compatible target fiber is unique. -/

noncomputable section

namespace BGG.TranslationRootCosetUpperClosure

open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open Weight Weight.RationalIntegralSubsystem Weight.RootCosetSubsystemLift Weight.RootCosetIntegralPart
open Weight.RationalWeylDistance Weight.RationalWeylChambers
open Verma.FiniteSimpleRationalNorm TranslationRootCosetFaceSign TranslationRootCosetFacet

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam mu : H →ₗ[K] K)

local notation "ρ" => Center.rho H Δ
local notation "ξ" => lam + Center.rho H Δ
local notation "P" => system H (lam + Center.rho H Δ)
local notation "S" => RootPairing.rootSpan (integralRootPairing H (lam + Center.rho H Δ)) ℚ
local notation "G" => rootCosetStabilizer H (lam + Center.rho H Δ)
local notation "I" => {a : H.root // IntegralRoot H (lam + Center.rho H Δ) a}

local instance fiberFintype : Fintype I := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

/-- Subsystem lifts carry each integral root exactly as the ambient Weyl label does. -/
theorem lift_root_index (g : G) (w : (P).weylGroup)
    (hw : ∀ z : S, (w • z).val = g.val • z.val) (a : I) :
    ((P).weylGroupToPerm w a).val = g.val.indexEquiv a.val := by
  have he := hw ((P).root a)
  rw [RootPairing.weylGroup_apply_root] at he
  apply (rootSystem H).root.injective
  change (rootSystem H).root ((P).weylGroupToPerm w a).val = (rootSystem H).root (g.val.indexEquiv a.val)
  exact he.trans (RootPairing.Hom.root_weightMap_apply (rootSystem H) (rootSystem H) a.val g.val.toHom)

/-- Integral coroot coordinates are carried to the corresponding actual shifted orbit coordinates. -/
theorem cast_lift_coroot (g : G) (w : (P).weylGroup)
    (hw : ∀ z : S, (w • z).val = g.val • z.val)
    (t : H →ₗ[K] K) (x : S)
    (hx : ∀ a : I, algebraMap ℚ K ((P).coroot' a x) = (t+ρ) ((rootSystem H).coroot a.val))
    (a : I) :
    algebraMap ℚ K ((P).coroot' a (w • x)) =
      (Center.dotAction H Δ g.val t+ρ) ((rootSystem H).coroot a.val) := by
  let b := (P).weylGroupToPerm w⁻¹ a
  have hb : (P).weylGroupToPerm w b = a := by simp [b,map_inv]
  have he := lift_root_index H Δ lam g w hw b
  rw [hb] at he
  have hc := Verma.shifted_coroot_dotAction H Δ g.val t b.val
  rw [← he] at hc
  rw [RootWords.coroot_smul]
  exact (hx b).trans hc.symm

/-- A rational representative with all integral coroot coordinates reproduces
the canonical projection and hence all Weyl displacements. -/
theorem lift_displacement (g : G) (w : (P).weylGroup)
    (hw : ∀ z : S, (w • z).val = g.val • z.val) (t : H →ₗ[K] K) (x : S)
    (hx : ∀ a : I, algebraMap ℚ K ((P).coroot' a x) = (t+ρ) ((rootSystem H).coroot a.val)) :
    (w • x).val-x.val = Center.dotAction H Δ g.val t-t := by
  have hspan : S ≤ ((integralRootPairing H ξ).rootSpan K).restrictScalars ℚ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ((integralRootPairing H ξ).rootSpanMem K i).property
  let z : (integralRootPairing H ξ).rootSpan K := ⟨x.val,hspan x.property⟩
  have hp : project H ξ (t+ρ) = z := by
    apply eq_of_coroots H ξ Δ
    intro a
    rw [project_coroot]
    have he := hx a
    rw [coroot_eq,cast_coroot] at he
    exact he.symm
  rw [hw]
  have he := displacement H ξ (t+ρ) g
  rw [hp] at he
  change g.val • x.val-x.val = g.val • (t+ρ)-ρ-t
  rw [← he]
  abel

/-- In a compatible closed-face translation, upper closure selects a unique
distinct source weight from each fiber. This allows singular source weights. -/
theorem source_eq_of_common_target (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (P).Base) (hf : InFace H Δ lam mu C) (g g' : G)
    (hg : upperWalls H Δ lam mu g) (hg' : upperWalls H Δ lam mu g')
    (he : Center.dotAction H Δ g.val mu = Center.dotAction H Δ g'.val mu) :
    Center.dotAction H Δ g.val lam = Center.dotAction H Δ g'.val lam := by
  obtain ⟨x,y,hF,hpair⟩ := exists_rational_face H Δ lam mu h C hf
  obtain ⟨w,hw₀⟩ := exists_lift H ξ g
  obtain ⟨w',hw'₀⟩ := exists_lift H ξ g'
  have hw : ∀ z : S, (w • z).val = g.val • z.val := hw₀
  have hw' : ∀ z : S, (w' • z).val = g'.val • z.val := hw'₀
  have hx (a : I) := (hpair a).1
  have hy (a : I) := (hpair a).2
  have hY : w • y = w' • y := by
    apply Subtype.ext
    have heq : (w • y).val-y.val = (w' • y).val-y.val := by
      rw [lift_displacement H Δ lam g w hw mu y hy,lift_displacement H Δ lam g' w' hw' mu y hy,he]
    exact sub_left_inj.mp heq
  let B := Weight.RationalIntegralSubsystem.base H Δ ξ
  have hpos (v : (P).weylGroup) (a : I)
      (ha : 0 < (P).coroot' a (v • y)) : 0 ≤ (P).coroot' a (v • x) := by
    rw [RootWords.coroot_smul] at ha ⊢
    apply nonneg_on_positive (P) C hF.1
    by_contra hneg
    exact (not_lt_of_ge (nonpos_on_negative (P) C hF.2.1 hneg)) ha
  have hzero (j : G) (v : (P).weylGroup)
      (hv : ∀ z : S, (v • z).val = j.val • z.val)
      (hj : upperWalls H Δ lam mu j) (a : I) (ha : B.IsPos a)
      (ha0 : (P).coroot' a (v • y) = 0) : (P).coroot' a (v • x) ≤ 0 := by
    have hpos_a : Δ.IsPos a.val :=
      (integralAmbientBase_isPos_iff H Δ ξ a).mp
        ((Weight.RationalRootBaseTransport.isPos_iff (integralRootPairing H ξ)
          (integralAmbientBase H Δ ξ) a).mp ha)
    have ht0 := cast_lift_coroot H Δ lam j v hv mu y hy a
    rw [ha0,map_zero] at ht0
    by_contra! hpos_a_x
    let b := (P).weylGroupToPerm v⁻¹ a
    obtain ⟨n,hn⟩ := b.property
    have heq : (P).coroot' a (v • x) = (n : ℚ) := by
      rw [RootWords.coroot_smul]
      apply FaithfulSMul.algebraMap_injective ℚ K
      rw [map_intCast]
      exact (hx b).trans hn
    rw [heq] at hpos_a_x
    have hn0 : 0 < n := by exact_mod_cast hpos_a_x
    have hncast : (n:K) = (n.toNat:K) := by exact_mod_cast (Int.toNat_of_nonneg hn0.le).symm
    have ht := cast_lift_coroot H Δ lam j v hv lam x hx a
    rw [heq,map_intCast,hncast] at ht
    exact hj a.val hpos_a ht0.symm n.toNat (by omega) ht.symm
  have hxy : w • x = w' • x :=
    eq_of_common_upper_side (P) B (w • y) (w • x) (w' • x) (w'*w⁻¹)
      (by rw [mul_smul,inv_smul_smul])
      (hpos w) (by rw [hY]; exact hpos w')
      (hzero g w hw hg) (by rw [hY]; exact hzero g' w' hw' hg')
  have heq : Center.dotAction H Δ g.val lam-lam = Center.dotAction H Δ g'.val lam-lam := by
    rw [← lift_displacement H Δ lam g w hw lam x hx,← lift_displacement H Δ lam g' w' hw' lam x hx,hxy]
  exact sub_left_inj.mp heq

end BGG.TranslationRootCosetUpperClosure

