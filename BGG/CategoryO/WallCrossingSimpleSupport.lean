import BGG.CategoryO.TranslationSimpleWallWeight
import BGG.CategoryO.TranslationWallPairedMultiplicity
import BGG.Weight.DominantDotBruhat

/-! The simple constituents of a wall-crossed surviving simple have controlled Weyl lengths. -/

noncomputable section

namespace BGG.WallCrossingSimpleSupport

open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO BGG.Verma Weight TranslationFunctors TranslationIntegralEquivalence TranslationVermaFiltration
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Verma.lieRingModule Verma.lieModule
  Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => RootPairing.weylGroup (rootSystem H)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- A simple constituent of a wall-crossed surviving simple is labeled by the adjacent
shorter element or by an element of strictly greater length than that shorter element. -/
theorem support (lam : H →ₗ[K] K) (hd : DominantIntegral H Δ lam) (i : Δ.support)
    (w : W) (hw : weylLength H Δ (w * weylSimple H Δ i) = weylLength H Δ w + 1)
    (ν : H →ₗ[K] K) :
    let hl := Center.integralWeight_of_dominantIntegral H Δ hd
    let mu := TranslationSimpleWallWeight.wallWeight H Δ lam i
    let hm := TranslationSimpleWallWeight.wall_integral H Δ lam hl i
    let Z := (TranslationSingleWall.wallCrossing H Δ lam mu hl hm).obj
      (orbitSimple H Δ lam (w * weylSimple H Δ i))
    0 < characterMultiplicity H Δ Z.property.1 ν →
      ∃ t : W, ν = Center.dotAction H Δ t.val lam ∧
        (t = w ∨ weylLength H Δ w < weylLength H Δ t) := by
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let mu := TranslationSimpleWallWeight.wallWeight H Δ lam i
  let hm := TranslationSimpleWallWeight.wall_integral H Δ lam hl i
  let χ := Center.centralCharacter H Δ lam
  let S := weylSimple H Δ i
  let v := w * S
  let T := translation H Δ lam mu (Center.integralWeight_sub H Δ hm hl)
  let R := translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)
  let F := TranslationSingleWall.wallCrossing H Δ lam mu hl hm
  let V := blockVerma H Δ χ (Center.dotAction H Δ v.val lam)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ v lam))
  let Y := orbitSimple H Δ lam v
  let B := F.obj V
  let Z := F.obj Y
  change 0 < characterMultiplicity H Δ Z.property.1 ν → _
  intro hpos
  obtain ⟨hf,hi,hu⟩ := TranslationSimpleWallWeight.setup H Δ lam hd i
  letI : T.IsLeftAdjoint := (TranslationAdjunction.adjunction H Δ lam mu
    (Center.integralWeight_sub H Δ hm hl) (Center.integralWeight_sub H Δ hl hm)).isLeftAdjoint
  letI : R.IsLeftAdjoint := (TranslationAdjunction.adjunction H Δ mu lam
    (Center.integralWeight_sub H Δ hl hm) (Center.integralWeight_sub H Δ hm hl)).isLeftAdjoint
  letI : F.IsLeftAdjoint := inferInstanceAs (T ⋙ R).IsLeftAdjoint
  let p : V ⟶ Y := ObjectProperty.homMk (ModuleCat.ofHom (Verma.maximalSubmodule H Δ
    (Center.dotAction H Δ v.val lam)).mkQ)
  letI : Epi p := (centralCategory_epi_iff_surjective H Δ χ p).mpr
    (Verma.maximalSubmodule H Δ (Center.dotAction H Δ v.val lam)).mkQ_surjective
  have he := TranslationWallPairedMultiplicity.multiplicity_le_of_surjective H Δ B.property.1 Z.property.1
    (F.map p).hom.hom ((centralCategory_epi_iff_surjective H Δ χ (F.map p)).mp inferInstance) ν
  have hb : 0 < characterMultiplicity H Δ B.property.1 ν := hpos.trans_le he
  have hs : v * S = w := by
    change (w * weylSimple H Δ i) * weylSimple H Δ i = w
    rw [mul_assoc, weylSimple_mul_self, mul_one]
  have hchar := TranslationSingleWall.wallCrossing_verma_character H Δ lam mu hd hm i hf hi hu v
  rw [show v * weylSimple H Δ i = w from hs] at hchar
  let hv := Verma.isInCategoryO H Δ (Center.dotAction H Δ v.val lam)
  let hW := Verma.isInCategoryO H Δ (Center.dotAction H Δ w.val lam)
  have hsum : characterMultiplicity H Δ B.property.1 =
      characterMultiplicity H Δ hv + characterMultiplicity H Δ hW := by
    unfold characterMultiplicity
    rw [← map_add]
    congr 1
    exact Subtype.ext hchar
  have happ := congrArg (fun a => a ν) hsum
  simp only [Finsupp.add_apply] at happ
  have hsplit : 0 < characterMultiplicity H Δ hv ν ∨ 0 < characterMultiplicity H Δ hW ν := by omega
  have orbit_of_positive (u : W)
      (hu : 0 < characterMultiplicity H Δ (Verma.isInCategoryO H Δ (Center.dotAction H Δ u.val lam)) ν) :
      ∃ t : W, ν = Center.dotAction H Δ t.val lam ∧ WeylBruhatLE H Δ u t := by
    obtain ⟨g,hg⟩ := Verma.exists_dotAction_of_characterMultiplicity_pos H Δ
      (Center.dotAction H Δ u.val lam) ν hu
    let t := g*u
    have ht : ν = Center.dotAction H Δ t.val lam := by
      change ν = Center.dotAction H Δ (g.val*u.val) lam
      rw [Center.dotAction_mul]
      exact hg.symm
    refine ⟨t,ht,(dominant_strongLinkage_iff_weylBruhatLE H Δ hd t u).mp ?_⟩
    rw [← ht]
    exact Verma.strongLinkage_of_characterMultiplicity_pos H Δ _ _ hu
  rcases hsplit with h | h
  · obtain ⟨t,ht,hBruhat⟩ := orbit_of_positive v h
    refine ⟨t,ht,Or.inr ?_⟩
    rcases weylBruhatLE_eq_or_length_lt H Δ hBruhat with h' | h'
    · rw [← h']
      exact (show weylLength H Δ w < weylLength H Δ v by change weylLength H Δ w < weylLength H Δ (w * weylSimple H Δ i); omega)
    · have hvlen : weylLength H Δ v = weylLength H Δ w + 1 := hw
      omega
  · obtain ⟨t,ht,hBruhat⟩ := orbit_of_positive w h
    rcases weylBruhatLE_eq_or_length_lt H Δ hBruhat with he | hlt
    · exact ⟨t,ht,Or.inl he.symm⟩
    · exact ⟨t,ht,Or.inr hlt⟩

end BGG.WallCrossingSimpleSupport
