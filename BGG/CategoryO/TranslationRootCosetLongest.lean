import BGG.CategoryO.TranslationRootCosetWallAction
import BGG.CategoryO.TranslationRootCosetDominant
import BGG.Weight.RationalParabolicLongest

/-! The explicit longest-element label in the dominant reverse translation example. -/

noncomputable section

namespace BGG.TranslationRootCosetSingleWall

open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem Weight.RootCosetPointStabilizer
open Weight.RationalWeylStabilizer Weight.RationalWeylDistance
open TranslationFunctors TranslationVermaFiltration TranslationRootCosetDominant
open TranslationRootCosetFacet TranslationRootCosetUpperClosure TranslationRootCosetFaceSign
open Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam mu : H →ₗ[K] K)

local notation "ρ" => Center.rho H Δ
local notation "ξ" => lam + Center.rho H Δ
local notation "I" => {a : H.root // IntegralRoot H (lam + Center.rho H Δ) a}
local notation "P" => system H (lam + Center.rho H Δ)
local notation "S" => RootPairing.rootSpan (integralRootPairing H (lam + Center.rho H Δ)) ℚ
local notation "G" => rootCosetStabilizer H (lam + Center.rho H Δ)

local instance longestFiberFintype : Fintype I := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

/-- Every rational subsystem Weyl element has a faithful ambient lift. -/
theorem exists_lift_of_subsystem (C : (P).Base) (w : (P).weylGroup) :
    ∃ g : G, ∀ x : S, (w • x).val = g.val • x.val := by
  obtain ⟨a,ha,_⟩ := RootWords.exists_minimal_word (P) C w
  refine ⟨ambientWord H Δ lam C a,?_⟩
  intro x
  rw [← ha]
  exact ambientWord_action H Δ lam C a x

/-- Choose a relative base whose positive roots are negative in the original system. -/
theorem exists_opposite_base :
    ∃ C : (P).Base, ∀ a : I, C.IsPos a → ¬ Δ.IsPos a.val := by
  let B := Weight.RationalIntegralSubsystem.base H Δ ξ
  let w := RootWords.longest (P) B
  let C := B.map w.val
  let f := RationalWeylWallSign.simpleHeight (P) B
  have hs (a : I) (ha : a ∈ C.support) : f ((P).root a) < 0 := by
    have hm : a ∈ B.support.image w.val.indexEquiv :=
      (congrArg (fun T : Finset I => a ∈ T) (B.support_map_eq w.val)).mp ha
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hm
    have hn : ¬ B.IsPos ((P).weylGroupToPerm w b) := fun hp =>
      ((RootWords.sign_of_max_length (P) B w (RootWords.length_longest (P) B) b).mp hp)
        (B.isPos_of_mem_support hb)
    exact RationalWeylWallSign.simpleHeight_neg_of_not_positive (P) B
      ((show (P).weylGroupToPerm w b = a from he) ▸ hn)
  refine ⟨C,?_⟩
  intro a ha hp
  have hn : f ((P).root a) < 0 := by
    apply ha.induction_on_add
    · exact hs
    · intro j k l hroot hj hk
      rw [hroot,map_add]
      exact add_neg hj (hs k hk)
  have hbp : B.IsPos a :=
    (Weight.RationalRootBaseTransport.isPos_iff (integralRootPairing H ξ)
      (integralAmbientBase H Δ ξ) a).mpr ((integralAmbientBase_isPos_iff H Δ ξ a).mpr hp)
  exact (not_lt_of_ge (RationalWeylWallSign.simpleHeight_pos_of_positive (P) B hbp).le) hn

/-- Any integral root of a translated target is already integral at the source. -/
theorem integral_of_target_translate (h : Center.IntegralWeight H Δ (mu-lam))
    (g : G) (a : H.root)
    (ha : IntegralRoot H (Center.dotAction H Δ g.val mu+ρ) a) :
    IntegralRoot H ξ a := by
  have hdiff : (mu+ρ)-(lam+ρ) = mu-lam := by abel
  have hG := rootCosetStabilizer_eq_of_compatible H Δ (lam+ρ) (mu+ρ) (hdiff.symm ▸ h)
  have hg : g.val ∈ rootCosetStabilizer H (mu+ρ) := hG ▸ g.property
  have hdelta : (Center.dotAction H Δ g.val mu+ρ)-(mu+ρ) ∈ rootLattice H := by
    simpa only [Center.dotAction,sub_add_cancel] using hg.2
  obtain ⟨n,hn⟩ := (Jantzen.Deformation.integralRoot_iff_of_sub_mem_rootLattice H (mu+ρ)
    (Center.dotAction H Δ g.val mu+ρ) hdelta a).mp ha
  obtain ⟨m,hm⟩ := Verma.integralWeight_coroot H Δ (mu-lam) h a
  refine ⟨n-m,?_⟩
  have he : lam+ρ = (mu+ρ)-(mu-lam) := by abel
  rw [he,LinearMap.sub_apply,hn,hm,Int.cast_sub]

/-- The relative longest element transports the target to its shifted dominant weight. -/
theorem lift_longest_is_dominant (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (P).Base) (hf : InFace H Δ lam mu C)
    (hC : ∀ a : I, C.IsPos a → ¬ Δ.IsPos a.val) (g : G)
    (hLift : ∀ x : S, (RootWords.longest (P) C • x).val = g.val • x.val) :
    Verma.ShiftedDominant H Δ (Center.dotAction H Δ g.val mu) := by
  intro a ha z hz hval
  obtain ⟨x,y,hF,hpair⟩ := exists_rational_face H Δ lam mu h C hf
  let b : I := ⟨a,integral_of_target_translate H Δ lam mu h g a ⟨z,hval⟩⟩
  have hpos := longest_opposite_nonneg (P) C y hF.2.1 b (fun hb => hC b hb ha)
  have he : (P).coroot' b (RootWords.longest (P) C • y) = (z : ℚ) := by
    apply FaithfulSMul.algebraMap_injective ℚ K
    rw [cast_lift_coroot H Δ lam g (RootWords.longest (P) C) hLift mu y (fun a => (hpair a).2),
      map_intCast]
    exact hval
  rw [he] at hpos
  exact (not_lt_of_ge (by exact_mod_cast hpos : 0 ≤ z)) hz

/-- Humphreys 7.13: the dominant target Verma translates to the projective cover at
the product of the longest integral Weyl element and a longest target stabilizer element. -/
theorem longest_product_projective (B : (rationalPairing H).Base)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base) (hf : InFace H Δ lam mu C)
    (hC : ∀ a : I, C.IsPos a → ¬ Δ.IsPos a.val) :
    ∃ (g s : G) (y : S) (r : (P).weylGroup),
      r • y = y ∧
      (∀ v : (P).weylGroup, v • y = y → RootWords.length (P) C v ≤ RootWords.length (P) C r) ∧
      (∀ x : S, (RootWords.longest (P) C • x).val = g.val • x.val) ∧
      (∀ x : S, (r • x).val = s.val • x.val) ∧
      (∀ a : I, algebraMap ℚ K ((P).coroot' a y) = (mu+ρ) ((rootSystem H).coroot a.val)) ∧
      let ν := Center.dotAction H Δ (g*s).val lam
      let hν : Center.centralCharacter H Δ ν = Center.centralCharacter H Δ lam :=
        AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam (g*s)) lam)
      let R := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
      Nonempty (R.obj (targetVerma H Δ lam mu g) ≅
        centralProjective H Δ (Center.centralCharacter H Δ lam) ν hν) := by
  obtain ⟨x,y,hF,hpair⟩ := exists_rational_face H Δ lam mu h C hf
  obtain ⟨r,hr,hmax,hneg⟩ := exists_maximal_stabilizer (P) C y hF.2.1
  obtain ⟨g,hg⟩ := exists_lift_of_subsystem H Δ lam C (RootWords.longest (P) C)
  obtain ⟨s,hs⟩ := exists_lift_of_subsystem H Δ lam C r
  have hact (v : S) : ((RootWords.longest (P) C*r) • v).val = (g*s).val • v.val := by
    rw [mul_smul,hg,hs,Subgroup.coe_mul,mul_smul]
  have hupper : upperWalls H Δ lam mu (g*s) := by
    intro a ha ha0 n hn hsrc
    let v := g*s
    have hdiff : (Center.dotAction H Δ v.val lam+ρ)-(lam+ρ) ∈ rootLattice H := by
      simpa only [Center.dotAction,sub_add_cancel] using v.property.2
    have hint := (Jantzen.Deformation.integralRoot_iff_of_sub_mem_rootLattice H ξ
      (Center.dotAction H Δ v.val lam+ρ) hdiff a).mp (show IntegralRoot H (Center.dotAction H Δ v.val lam+ρ) a from
        ⟨(n:ℤ),by rw [Int.cast_natCast]; exact hsrc⟩)
    let b : I := ⟨a,hint⟩
    let w := RootWords.longest (P) C*r
    have he : (P).coroot' b (w • y)=0 := by
      apply FaithfulSMul.algebraMap_injective ℚ K
      rw [cast_lift_coroot H Δ lam v w hact mu y (fun a => (hpair a).2),map_zero]
      exact ha0
    have hp : (P).coroot' b (w • x)=(n:ℚ) := by
      apply FaithfulSMul.algebraMap_injective ℚ K
      rw [cast_lift_coroot H Δ lam v w hact lam x (fun a => (hpair a).1),map_natCast]
      exact hsrc
    have hle := longest_product_upper (P) C hF r hneg b (fun hb => hC b hb ha) he
    rw [hp] at hle
    exact (not_lt_of_ge hle) (Nat.cast_pos.mpr hn)
  have hfix : Center.dotAction H Δ s.val mu = mu := by
    have he := lift_displacement H Δ lam s r hs mu y (fun a => (hpair a).2)
    rw [hr,sub_self] at he
    exact sub_eq_zero.mp he.symm
  have hsame : Center.dotAction H Δ (g*s).val mu = Center.dotAction H Δ g.val mu := by
    rw [Subgroup.coe_mul,Center.dotAction_mul,hfix]
  let R := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
  let ψ := Center.centralCharacter H Δ mu
  let ν := Center.dotAction H Δ (g*s).val mu
  let d : Center.centralCharacter H Δ ν = ψ :=
    AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam (g*s)) mu)
  have hDOM := lift_longest_is_dominant H Δ lam mu h C hf hC g hg
  have hDOM' : Verma.ShiftedDominant H Δ ν := by
    change Verma.ShiftedDominant H Δ (Center.dotAction H Δ (g*s).val mu)
    rw [hsame]
    exact hDOM
  obtain ⟨e⟩ := blockVerma_iso_projective H Δ ψ ν d hDOM'
  obtain ⟨f⟩ := TranslationRootCosetProjective.projective_iso H Δ lam mu B h C hf (g*s) hupper
  let eq := targetVerma_eq H Δ lam mu g (g*s) hsame.symm
  exact ⟨g,s,y,r,hr,hmax,hg,hs,(fun a => (hpair a).2),⟨R.mapIso (eqToIso eq) ≪≫ R.mapIso e ≪≫ f⟩⟩

end BGG.TranslationRootCosetSingleWall

