import BGG.CategoryO.TranslationRootCosetProjective
import BGG.CategoryO.TranslationSingleWall

/-! A single relative integral wall has an actual two-label translation fiber. -/

noncomputable section

namespace BGG.TranslationRootCosetSingleWall

open CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open Weight Weight.RationalIntegralSubsystem Weight.RootCosetSubsystemLift
open Weight.RootCosetPointStabilizer Weight.RationalWeylStabilizer
open TranslationFunctors TranslationIntegralEquivalence TranslationRootCosetFacet
open TranslationRootCosetFaceSign TranslationRootCosetUpperClosure Verma.FiniteSimpleRationalNorm

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam mu : H →ₗ[K] K)

local notation "ρ" => Center.rho H Δ
local notation "ξ" => lam + Center.rho H Δ
local notation "P" => system H (lam + Center.rho H Δ)
local notation "G" => rootCosetStabilizer H (lam + Center.rho H Δ)
local notation "S" => RootPairing.rootSpan (integralRootPairing H (lam + Center.rho H Δ)) ℚ
local notation "W" => RootPairing.weylGroup (rootSystem H)

local instance singleWallFintype : Fintype {a : H.root // IntegralRoot H ξ a} := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

/-- The actual ambient reflection through a chosen simple root of the relative subsystem. -/
def reflection (C : (P).Base) (i : C.support) : G :=
  ⟨RootPairing.Equiv.reflection (rootSystem H) i.val.val,
    integralReflection_mem_rootCosetStabilizer H ξ i.val.val i.val.property⟩

/-- The ambient integral reflection acts through the actual subsystem reflection. -/
theorem reflection_lift (C : (P).Base) (i : C.support) (x : S) :
    (RootWords.simple (P) C i • x).val = (reflection H Δ lam C i).val • x.val := by
  have he := congrArg Subtype.val (rootInclusion_reflection H ξ i.val x)
  exact he.trans (coe_reflection H i.val.val (rootInclusion H ξ x))

/-- At a relative zero wall, the two paired Weyl labels translate to the same target. -/
theorem paired_target (C : (P).Base) (i : C.support)
    (hi : (mu+ρ) ((rootSystem H).coroot i.val.val) = 0) (g : G) :
    Center.dotAction H Δ (g*reflection H Δ lam C i).val mu =
      Center.dotAction H Δ g.val mu := by
  change Center.dotAction H Δ (g.val * RootPairing.Equiv.reflection (rootSystem H) i.val.val) mu = _
  rw [Center.dotAction_mul,Verma.rootDotWeight_eq,hi,zero_smul,sub_zero]

/-- Away from that wall in the source, the two source weights are distinct. -/
theorem paired_source_ne (C : (P).Base) (i : C.support)
    (hi : (lam+ρ) ((rootSystem H).coroot i.val.val) ≠ 0) (g : G) :
    Center.dotAction H Δ (g*reflection H Δ lam C i).val lam ≠
      Center.dotAction H Δ g.val lam := by
  intro he
  change Center.dotAction H Δ (g.val * RootPairing.Equiv.reflection (rootSystem H) i.val.val) lam = _ at he
  rw [Center.dotAction_mul] at he
  have hdot : Function.Injective (Center.dotAction H Δ g.val) := by
    intro a b hab
    have hh := congrArg (Center.dotAction H Δ g.val⁻¹) hab
    simpa only [← Center.dotAction_mul,inv_mul_cancel,Center.dotAction_one] using hh
  have he' := hdot he
  rw [Verma.rootDotWeight_eq] at he'
  exact hi ((smul_eq_zero.mp (sub_eq_self.mp he')).resolve_right ((rootSystem H).ne_zero i.val.val))

/-- In a relative closed face with exactly one simple zero wall, the fiber contains
exactly a label and its product with the wall reflection. -/
theorem fiber_iff (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (P).Base) (hf : InFace H Δ lam mu C) (i : C.support)
    (hi : (mu+ρ) ((rootSystem H).coroot i.val.val) = 0)
    (hu : ∀ j : C.support, (mu+ρ) ((rootSystem H).coroot j.val.val) = 0 → j = i)
    (g v : G) :
    Center.dotAction H Δ v.val mu = Center.dotAction H Δ g.val mu ↔
      v = g ∨ v = g*reflection H Δ lam C i := by
  constructor
  · intro he
    let d := g⁻¹*v
    have hd : Center.dotAction H Δ d.val mu = mu := by
      change Center.dotAction H Δ (g.val⁻¹*v.val) mu = _
      rw [Center.dotAction_mul,he,← Center.dotAction_mul,inv_mul_cancel,Center.dotAction_one]
    obtain ⟨x,y,hF,hpair⟩ := exists_rational_face H Δ lam mu h C hf
    obtain ⟨w,hw₀⟩ := exists_lift H ξ d
    have hw : ∀ z : S, (w • z).val = d.val • z.val := hw₀
    have hy : w • y = y := by
      apply Subtype.ext
      apply sub_eq_zero.mp
      rw [lift_displacement H Δ lam d w hw mu y (fun a => (hpair a).2),hd,sub_self]
    have hzero (j : C.support) (hj : (P).coroot' j y = 0) : j = i := by
      apply hu
      have hc := (hpair j.val).2
      rw [hj,map_zero] at hc
      exact hc.symm
    obtain hw1 | hws := eq_one_or_simple_of_single_wall (P) C y hF.2.1 i hzero w hy
    · have hdo : d=1 := eq_of_same_subsystem_action H ξ d 1 (fun z => by
        have hz := hw z
        rw [hw1,one_smul] at hz
        simpa only [Subgroup.coe_one,one_smul] using hz.symm)
      exact Or.inl (by calc
        v = g*d := by dsimp [d]; group
        _ = g := by rw [hdo,mul_one])
    · have hds : d=reflection H Δ lam C i := eq_of_same_subsystem_action H ξ d _ (fun z => by
        exact (hw z).symm.trans (hws ▸ reflection_lift H Δ lam C i z))
      exact Or.inr (by calc
        v = g*d := by dsimp [d]; group
        _ = _ := by rw [hds])
  · rintro (rfl|rfl)
    · rfl
    · exact paired_target H Δ lam mu C i hi g

/-- If one of the two distinct source weights survives, its partner is killed. -/
theorem paired_isZero (B : (rationalPairing H).Base)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base) (hf : InFace H Δ lam mu C)
    (i : C.support) (hi : (mu+ρ) ((rootSystem H).coroot i.val.val) = 0)
    (hr : (lam+ρ) ((rootSystem H).coroot i.val.val) ≠ 0)
    (g : G) (hg : upperWalls H Δ lam mu g) :
    IsZero ((translation H Δ lam mu h).obj (orbitSimple H Δ lam
      (label H Δ lam (g*reflection H Δ lam C i)))) := by
  by_contra hn
  let v := g*reflection H Δ lam C i
  have hv := (nonzero_iff_upperWalls H Δ lam mu B h C hf v).mp hn
  have he := source_eq_of_common_target H Δ lam mu h C hf v g hv hg (paired_target H Δ lam mu C i hi g)
  exact paired_source_ne H Δ lam C i hr g he

end BGG.TranslationRootCosetSingleWall

