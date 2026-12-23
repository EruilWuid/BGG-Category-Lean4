import BGG.CategoryO.TranslationRootCosetRoundTrip
import BGG.CategoryO.TranslationWallPairedMultiplicity

/-! Actual composition multiplicities after reverse translation from a single relative wall. -/

noncomputable section

namespace BGG.TranslationRootCosetSingleWall

open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetUpperClosure TranslationRootCosetProjective
open TranslationReverseVerma TranslationVermaFiltration TranslationCharacters
open TranslationWallRoundTrip TranslationWallPairedMultiplicity Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam mu : H →ₗ[K] K)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "P" => system H (lam + Center.rho H Δ)
local notation "G" => rootCosetStabilizer H (lam + Center.rho H Δ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

/-- A surviving source label has multiplicity two in the reversed simple exactly
when it is in the same target fiber, and otherwise zero. -/
theorem surviving_multiplicity (B : (rationalPairing H).Base)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base) (hf : InFace H Δ lam mu C)
    (i : C.support)
    (hi : (mu+ρ) ((rootSystem H).coroot i.val.val) = 0)
    (hu : ∀ j : C.support, (mu+ρ) ((rootSystem H).coroot j.val.val)=0 → j=i)
    (hr : (lam+ρ) ((rootSystem H).coroot i.val.val) ≠ 0)
    (g v : G) (hv : upperWalls H Δ lam mu v) :
    let R := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
    let Z := R.obj (orbitSimple H Δ mu (label H Δ lam g))
    characterMultiplicity H Δ Z.property.1 (Center.dotAction H Δ v.val lam) =
      if Center.dotAction H Δ v.val mu = Center.dotAction H Δ g.val mu then 2 else 0 := by
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let h' := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let T := translation H Δ lam mu h
  let R := translation H Δ mu lam h'
  let η := Center.dotAction H Δ v.val lam
  let ν := Center.dotAction H Δ v.val mu
  let ξ := Center.dotAction H Δ g.val mu
  let hη : Center.centralCharacter H Δ η = χ :=
    AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam v) lam)
  let hν : Center.centralCharacter H Δ ν = ψ :=
    AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam v) mu)
  let Z := R.obj (orbitSimple H Δ mu (label H Δ lam g))
  let p := centralProjective H Δ ψ ν hν
  let q := centralProjective H Δ χ η hη
  let a : R ⊣ T := TranslationAdjunction.adjunction H Δ mu lam h' h
  obtain ⟨e⟩ := TranslationRootCosetProjective.projective_iso H Δ lam mu B h C hf v hv
  let d : R.obj p ≅ q := e
  have hdim := (Linear.homCongr K d.symm (Iso.refl Z)).finrank_eq.trans
    (linearAdjointHom (K := K) a p Z).finrank_eq
  have hc := congrArg ((simpleCharacterBasis H Δ).coord ν)
    (simple_character_double H Δ lam mu B h C hf i hi hu hr g)
  simp only [map_add,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply] at hc
  change characterMultiplicity H Δ (T.obj Z).property.1 ν =
    (if ξ=ν then 1 else 0) + (if ξ=ν then 1 else 0) at hc
  have htwo : characterMultiplicity H Δ (T.obj Z).property.1 ν = (if ν=ξ then 2 else 0) := by
    by_cases he : ν=ξ
    · simpa only [if_pos he,if_pos he.symm,one_add_one_eq_two] using hc
    · simpa only [if_neg he,if_neg (Ne.symm he),add_zero] using hc
  calc
    characterMultiplicity H Δ Z.property.1 η = (finrank K (q ⟶ Z) : ℤ) :=
      (projective_hom_multiplicity H Δ χ η hη Z).symm
    _ = (finrank K (p ⟶ T.obj Z) : ℤ) := congrArg (fun n : ℕ => (n:ℤ)) hdim
    _ = (if ν=ξ then 2 else 0) := (projective_hom_multiplicity H Δ ψ ν hν (T.obj Z)).trans htwo

/-- In the reversed simple, the surviving simple itself occurs exactly twice. -/
theorem surviving_multiplicity_two (B : (rationalPairing H).Base)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base) (hf : InFace H Δ lam mu C)
    (i : C.support)
    (hi : (mu+ρ) ((rootSystem H).coroot i.val.val) = 0)
    (hu : ∀ j : C.support, (mu+ρ) ((rootSystem H).coroot j.val.val)=0 → j=i)
    (hr : (lam+ρ) ((rootSystem H).coroot i.val.val) ≠ 0) (g : G) (hg : upperWalls H Δ lam mu g) :
    let R := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
    let Z := R.obj (orbitSimple H Δ mu (label H Δ lam g))
    characterMultiplicity H Δ Z.property.1 (Center.dotAction H Δ g.val lam) = 2 := by
  simpa only [ite_true] using surviving_multiplicity H Δ lam mu B h C hf i hi hu hr g g hg

/-- The surviving label is strictly below its partner in the actual root order. -/
theorem surviving_le_partner (C : (P).Base) (hf : InFace H Δ lam mu C) (i : C.support)
    (hi : (mu+ρ) ((rootSystem H).coroot i.val.val) = 0)
    (hr : (lam+ρ) ((rootSystem H).coroot i.val.val) ≠ 0) (g : G) (hg : upperWalls H Δ lam mu g) :
    WeightLE (k := K) (fun j : Δ.support => (rootSystem H).root j)
      (Center.dotAction H Δ g.val lam) (Center.dotAction H Δ (g*reflection H Δ lam C i).val lam) := by
  let w := label H Δ lam g
  let a := g.val.indexEquiv i.val.val
  obtain ⟨n,hn⟩ := hf.1 i
  have hpos : 0 < n := by
    by_contra! h
    have hn0 : n = 0 := by omega
    exact hr (by simpa only [hn0,Nat.cast_zero] using hn)
  have hsrc :=
    (Verma.shifted_coroot_dotAction H Δ g.val lam i.val.val).trans hn
  have htgt :=
    (Verma.shifted_coroot_dotAction H Δ g.val mu i.val.val).trans hi
  have hneg : ¬ Δ.IsPos a := fun ha => hg a ha htgt n hpos hsrc
  letI := (rootSystem H).indexNeg
  have hminus : Δ.IsPos (-a) := (RootPairing.Base.IsPos.neg_iff_not Δ a).mpr hneg
  let s := RootPairing.Equiv.reflection (rootSystem H) i.val.val
  let r := RootPairing.Equiv.reflection (rootSystem H) a
  have hconj : r = g.val*s*g.val⁻¹ := by
    exact congrArg Subtype.val (weyl_reflection_conjugate H w i.val.val)
  have hgs : (g*reflection H Δ lam C i).val = r*g.val := by
    change g.val*s = r*g.val
    rw [hconj,mul_assoc,inv_mul_cancel,mul_one]
  have hroot : (rootSystem H).root (-a) = -(rootSystem H).root a := by
    change (rootSystem H).root ((rootSystem H).reflectionPerm a a) = _
    rw [RootPairing.root_reflectionPerm,(rootSystem H).reflection_apply_self]
  apply Verma.weightLE_of_sub_eq_nat_root H Δ (-a) hminus n
  rw [hgs,Center.dotAction_mul,show r = RootPairing.Equiv.reflection (rootSystem H) a from rfl,
    Verma.rootDotWeight_eq,show
      (Center.dotAction H Δ g.val lam+ρ) ((rootSystem H).coroot a) = (n:K) from hsrc,hroot]
  module

/-- Humphreys 7.14(e): the killed partner occurs once in the actual reversed simple. -/
theorem paired_multiplicity_one (B : (rationalPairing H).Base)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base) (hf : InFace H Δ lam mu C)
    (i : C.support)
    (hi : (mu+ρ) ((rootSystem H).coroot i.val.val) = 0)
    (hu : ∀ j : C.support, (mu+ρ) ((rootSystem H).coroot j.val.val)=0 → j=i)
    (hr : (lam+ρ) ((rootSystem H).coroot i.val.val) ≠ 0) (g : G) (hg : upperWalls H Δ lam mu g) :
    let R := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
    let Z := R.obj (orbitSimple H Δ mu (label H Δ lam g))
    characterMultiplicity H Δ Z.property.1 (Center.dotAction H Δ (g*reflection H Δ lam C i).val lam) = 1 := by
  letI : IsNoetherianRing U := enveloping_isNoetherianRing
  let w := label H Δ lam g
  let v := g*reflection H Δ lam C i
  let η := Center.dotAction H Δ g.val lam
  let ζ := Center.dotAction H Δ v.val lam
  let ν := Center.dotAction H Δ g.val mu
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let h' := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let R := translation H Δ mu lam h'
  letI : R.IsLeftAdjoint := (TranslationAdjunction.adjunction H Δ mu lam h' h).isLeftAdjoint
  let S := orbitSimple H Δ mu w
  let Z := R.obj S
  let A := blockVerma H Δ ψ ν (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
  let N := R.obj A
  let b : A ⟶ S := ObjectProperty.homMk (ModuleCat.ofHom (Verma.maximalSubmodule H Δ ν).mkQ)
  letI : Epi b := (centralCategory_epi_iff_surjective H Δ ψ b).mpr (Verma.maximalSubmodule H Δ ν).mkQ_surjective
  let q := (R.map b).hom.hom
  have hq : Function.Surjective q := (centralCategory_epi_iff_surjective H Δ χ (R.map b)).mp inferInstance
  obtain ⟨a,p,ha,hp,hex,_⟩ := reverse_verma_sequence H Δ lam mu B h C hf i hi hu hr g hg
  let hN := N.property.1
  let hZ := Z.property.1
  let hη := Verma.isInCategoryO H Δ η
  let hζ := Verma.isInCategoryO H Δ ζ
  have hzero : characterMultiplicity H Δ hη ζ = 0 := by
    have hnn := characterMultiplicity_nonneg H Δ hη ζ
    by_contra hne
    have hpos : 0 < characterMultiplicity H Δ hη ζ := by omega
    have hle := Verma.strongLinkage_weightLE H Δ
      (Verma.strongLinkage_of_characterMultiplicity_pos H Δ η ζ hpos)
    exact paired_source_ne H Δ lam C i hr g
      (weightLE_antisymm Δ.linearIndepOn_root hle (surviving_le_partner H Δ lam mu C hf i hi hr g hg))
  have hupper : characterMultiplicity H Δ hZ ζ ≤ 1 := by
    have hb := multiplicity_le_of_surjective H Δ hN hZ q hq ζ
    have hc := multiplicity_add_of_exact H Δ hζ hN hη a p ha hp hex ζ
    rw [hzero,Verma.characterMultiplicity_highest] at hc
    omega
  let j := q.comp a
  have hj : j ≠ 0 := by
    intro hn
    have hk : p.ker ≤ q.ker := by
      rw [LinearMap.exact_iff.mp hex]
      rintro _ ⟨x,rfl⟩
      exact DFunLike.congr_fun hn x
    obtain ⟨f,hsurj⟩ := factor_surjections p q hp hq hk
    have hm := multiplicity_le_of_surjective H Δ hη hZ f hsurj η
    have hh := surviving_multiplicity_two H Δ lam mu B h C hf i hi hu hr g hg
    rw [Verma.characterMultiplicity_highest] at hm
    change characterMultiplicity H Δ hZ η = 2 at hh
    omega
  have hker : j.rangeRestrict.ker ≤ (Verma.maximalSubmodule H Δ ζ).mkQ.ker := by
    rw [LinearMap.ker_rangeRestrict,Submodule.ker_mkQ]
    exact Verma.proper_le_maximalSubmodule H Δ ζ _ (fun hk => hj (LinearMap.ker_eq_top.mp hk))
  have hs : Function.Surjective j.rangeRestrict := by
    rintro ⟨y,⟨x,hx⟩⟩
    exact ⟨x,Subtype.ext hx⟩
  obtain ⟨f,hf⟩ := factor_surjections j.rangeRestrict (Verma.maximalSubmodule H Δ ζ).mkQ
    hs (Verma.maximalSubmodule H Δ ζ).mkQ_surjective hker
  have hb := multiplicity_le_of_surjective H Δ (hZ.submodule j.range)
    (Verma.simpleQuotient_isInCategoryO H Δ ζ) f hf ζ
  have hin := characterMultiplicity_le_of_injective H Δ (hZ.submodule j.range) hZ
    j.range.subtype j.range.subtype_injective ζ
  rw [characterMultiplicity_simple,Finsupp.single_eq_same] at hb
  change characterMultiplicity H Δ hZ ζ = 1
  omega

/-- Every other simple constituent in the source joint block is killed by forward translation. -/
theorem other_factor_isZero (B : (rationalPairing H).Base)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base) (hf : InFace H Δ lam mu C)
    (i : C.support)
    (hi : (mu+ρ) ((rootSystem H).coroot i.val.val) = 0)
    (hu : ∀ j : C.support, (mu+ρ) ((rootSystem H).coroot j.val.val)=0 → j=i)
    (hr : (lam+ρ) ((rootSystem H).coroot i.val.val) ≠ 0) (g : G) (hg : upperWalls H Δ lam mu g)
    (v : G) (hne : Center.dotAction H Δ v.val lam ≠ Center.dotAction H Δ g.val lam)
    (hpos : let R := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
      let Z := R.obj (orbitSimple H Δ mu (label H Δ lam g))
      0 < characterMultiplicity H Δ Z.property.1 (Center.dotAction H Δ v.val lam)) :
    IsZero ((translation H Δ lam mu h).obj (orbitSimple H Δ lam (label H Δ lam v))) := by
  by_contra hn
  have hv := (nonzero_iff_upperWalls H Δ lam mu B h C hf v).mp hn
  have hm := surviving_multiplicity H Δ lam mu B h C hf i hi hu hr g v hv
  have he : Center.dotAction H Δ v.val mu = Center.dotAction H Δ g.val mu := by
    by_contra he
    dsimp only at hm hpos
    rw [if_neg he] at hm
    exact (ne_of_gt hpos) hm
  exact hne (source_eq_of_common_target H Δ lam mu h C hf v g hv hg he)

end BGG.TranslationRootCosetSingleWall

