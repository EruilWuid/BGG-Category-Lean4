import BGG.Examples.Sl3.WallWordLabels
import BGG.CategoryO.WallWordFirstProjective
import BGG.CategoryO.ProjectiveTwoStandardTerms
import BGG.CategoryO.TranslationRootCosetWallChainStart
import BGG.Weight.WeylLongestComplement

/-! Humphreys 7.16 in type A2: the actual eight standard factors and the projective direct sum. -/

noncomputable section

namespace BGG.Examples.Sl3

open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO TranslationFunctors TranslationVermaFiltration TranslationCharacters TranslationWallWord
open BGG.Weight ProjectiveClassification
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Δ" => standardBase
local notation "Wt" => cartan →ₗ[ℂ] ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ Algebra
private abbrev Sl3Category := CategoryO.{0,0,0} ℂ Algebra cartan (nPos cartan standardBase)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option maxRecDepth 4096

private theorem longest_index : weylElement 5 = RootWords.longest (rootSystem cartan) Δ := by
  let w₀ := RootWords.longest (rootSystem cartan) Δ
  obtain ⟨k,hk⟩ := weylElement_surjective w₀
  have h : weylLength cartan Δ (weylElement 5) ≤ weylLength cartan Δ w₀ := by
    simp only [weylLength_eq_rootWords_length]
    exact RootWords.length_longest (rootSystem cartan) Δ (weylElement 5)
  rw [← hk,weylLength_element,weylLength_element] at h
  have hk' : k=5 := by
    fin_cases k <;> first | decide | exact (not_le_of_gt (by decide) h).elim
  subst k
  exact hk

/-- The longest label is the actual regular antidominant label of the chosen integral dominant block. -/
theorem lastLabel_antidominant (lam : Wt) (h : DominantIntegral cartan Δ lam) :
    ∀ a : cartan.root, (Δ).IsPos a → ∀ n : ℕ, 0<n →
      (orbitWeight lam 5+Center.rho cartan Δ) ((rootSystem cartan).coroot a) ≠ (n:ℂ) := by
  have hd := FiniteRepresentation.dominantIntegral_add cartan Δ h (Center.rho_dominantIntegral cartan Δ)
  simpa only [orbitWeight,longest_index] using
    Verma.ShiftedDominantEmbeddings.longest_antidominant cartan Δ lam hd

/-- The actual Verma module at the longest label is the simple antidominant module in the block. -/
def lastLabelSimpleIso (lam : Wt) (hd : DominantIntegral cartan Δ lam) :
    orbitVerma cartan Δ lam (weylElement 5) ≅ TranslationIntegralEquivalence.orbitSimple cartan Δ lam (weylElement 5) := by
  let ν := orbitWeight lam 5
  have hs := (Verma.simple_iff_no_positive_wall cartan Δ ν).mpr (lastLabel_antidominant lam hd)
  have h := (Verma.maximalSubmodule_eq_bot_iff_simple cartan Δ ν).mpr hs
  exact ObjectProperty.isoMk _ (Submodule.quotEquivOfEqBot _ h).symm.toModuleIso

/-- Either actual wall word applied to the simple antidominant module gives an eight-factor Verma flag. -/
theorem two_wall_words_antidominantSimple_flags (lam : Wt) (hd : DominantIntegral cartan Δ lam) (i : Fin 2) :
    let T := TranslationWallWord.word cartan Δ lam hd ([i,1-i,i].map simpleIndex)
    ∃ F : VermaFiltration (M := (T.obj (TranslationIntegralEquivalence.orbitSimple cartan Δ lam (weylElement 5))).obj)
      cartan Δ, F.length = 8 := by
  let T := TranslationWallWord.word cartan Δ lam hd ([i,1-i,i].map simpleIndex)
  obtain ⟨F,hF⟩ := two_wall_words_vermaFlags lam hd 5 i
  let e := (centralCategoryInclusion cartan Δ (Center.centralCharacter cartan Δ lam)).mapIso
    (T.mapIso (lastLabelSimpleIso lam hd))
  exact ⟨F.transport e.toLinearEquiv,hF⟩

/-- The two-step projective cover at the first adjacent wall has the two indicated standard terms. -/
theorem firstWallProjective_multiplicity (lam : Wt) (hd : DominantIntegral cartan Δ lam) (i : Fin 2) :
    vermaMultiplicity cartan Δ (P cartan Δ (orbitWeight lam (firstWallIndex i))).property =
      Finsupp.single lam 1+Finsupp.single (orbitWeight lam (firstWallIndex i)) 1 := by
  have hv : weylSimple cartan Δ (simpleIndex i) = weylElement (firstWallIndex i) := by
    rw [weylSimple_simpleIndex]
    fin_cases i <;> rfl
  obtain ⟨e⟩ := atSimple_dominantVerma_projectiveIso cartan Δ lam hd (simpleIndex i)
  let J := centralCategoryToO cartan Δ (Center.centralCharacter cartan Δ lam)
  have he := objCharacter_eq_of_iso cartan Δ (J.mapIso e)
  have h := he.symm.trans (atSimple_verma cartan Δ lam hd (simpleIndex i) (1:Weyl))
  rw [OneMemClass.coe_one,Center.dotAction_one,one_mul,hv] at h
  have hh := congrArg (vermaCharacterBasis cartan Δ).repr h
  rw [map_add,Basis.repr_self,Basis.repr_self] at hh
  exact hh

theorem dominantProjective_multiplicity (lam : Wt) (hd : DominantIntegral cartan Δ lam) :
    vermaMultiplicity cartan Δ (P cartan Δ lam).property = Finsupp.single lam 1 := by
  obtain ⟨e⟩ := dominantVerma_projectiveIso cartan Δ lam hd
  let J := centralCategoryToO cartan Δ (Center.centralCharacter cartan Δ lam)
  have h := (objCharacter_eq_of_iso cartan Δ (J.mapIso e)).symm.trans
    (show objCharacter cartan Δ (J.obj (orbitVerma cartan Δ lam (1:Weyl))) = vermaCharacterBasis cartan Δ lam from
      by simpa only [orbitVerma,OneMemClass.coe_one,Center.dotAction_one] using
        objCharacter_blockVerma cartan Δ (Center.centralCharacter cartan Δ lam) lam rfl)
  have hh := congrArg (vermaCharacterBasis cartan Δ).repr h
  rw [Basis.repr_self] at hh
  exact hh

/-- The six actual Verma coefficients at the principal orbit labels, each counted once. -/
def fullOrbitMultiplicity (lam : Wt) : Wt →₀ ℤ :=
  ∑ j : Fin 6, Finsupp.single (orbitWeight lam j) 1

theorem antidominantProjective_multiplicity (lam : Wt) (hd : DominantIntegral cartan Δ lam) :
    vermaMultiplicity cartan Δ (P cartan Δ (orbitWeight lam 5)).property = fullOrbitMultiplicity lam := by
  let ν := orbitWeight lam 5
  have ha := lastLabel_antidominant lam hd
  let weylLabel : Center.simpleReflectionGroup cartan Δ := ⟨(weylElement 5).val,by
    rw [Center.simpleReflectionGroup_eq_weylGroup]
    exact (weylElement 5).property⟩
  have hl : Center.IntegralWeight cartan Δ ν := CategoryO.integralWeight_dotAction cartan Δ weylLabel lam
    (Center.integralWeight_of_dominantIntegral cartan Δ hd)
  have hχ : Center.centralCharacter cartan Δ ν = Center.centralCharacter cartan Δ lam :=
    AlgHom.ext (Center.centralCharacter_weyl_dotAction cartan Δ (weylElement 5) lam)
  obtain ⟨F⟩ := P_has_vermaFiltration cartan Δ ν
  ext μ
  rw [F.vermaMultiplicity_eq_vector cartan Δ (P cartan Δ ν).property,F.multiplicityVector_apply,
    Verma.antidominantIntegral_projective_flag cartan Δ ν hl ha,hχ]
  change (↑(if Center.centralCharacter cartan Δ μ = Center.centralCharacter cartan Δ lam then (1:ℕ) else 0):ℤ) =
    (fullOrbitMultiplicity lam) μ
  rw [fullOrbitMultiplicity,Finsupp.finset_sum_apply]
  by_cases h : Center.centralCharacter cartan Δ μ = Center.centralCharacter cartan Δ lam
  · obtain ⟨w,hw⟩ := (Center.centralCharacter_eq_iff_weylDotOrbit cartan Δ μ lam).mp h
    obtain ⟨j,rfl⟩ := weylElement_surjective w
    rw [if_pos h,Nat.cast_one,Finset.sum_eq_single j]
    · rw [← hw]
      change (1:ℤ) = (Finsupp.single (orbitWeight lam j) 1) (orbitWeight lam j)
      rw [Finsupp.single_eq_same]
    · intro k _ hkj
      apply Finsupp.single_eq_of_ne
      intro he
      apply hkj
      apply weylElement_injective
      apply dominant_weylDot_injective cartan Δ hd
      exact he.symm.trans hw.symm
    · simp
  · rw [if_neg h,Nat.cast_zero]
    symm
    apply Finset.sum_eq_zero
    intro j _
    apply Finsupp.single_eq_of_ne
    intro he
    apply h
    rw [he]
    exact AlgHom.ext (Center.centralCharacter_weyl_dotAction cartan Δ (weylElement j) lam)

/-- The actual three-step wall word applied to the dominant Verma. -/
def dominantWallWordObject (lam : Wt) (hd : DominantIntegral cartan Δ lam) (i : Fin 2) : Sl3Category :=
  (centralCategoryToO cartan Δ (Center.centralCharacter cartan Δ lam)).obj
    ((TranslationWallWord.word cartan Δ lam hd ([i,1-i,i].map simpleIndex)).obj
      (orbitVerma cartan Δ lam (weylElement 0)))

theorem dominantWallWord_projective (lam : Wt) (hd : DominantIntegral cartan Δ lam) (i : Fin 2) :
    Projective (dominantWallWordObject lam hd i) := by
  obtain ⟨e⟩ := dominantVerma_projectiveIso cartan Δ lam hd
  let χ := Center.centralCharacter cartan Δ lam
  have hV : Projective (orbitVerma cartan Δ lam (weylElement 0)) :=
    Projective.of_iso e.symm (centralProjective_projective cartan Δ χ lam rfl)
  let I := CentralProjectionHom.projectionRight cartan Δ χ
  letI : (projection cartan Δ χ).IsLeftAdjoint := (CentralProjectionHom.projectionLeft cartan Δ χ).isLeftAdjoint
  exact I.map_projective _ (word_projective cartan Δ lam hd _ _ hV)

/-- The actual expansion gives all six standards and the two terms of the projective at the first wall. -/
theorem dominantWallWord_multiplicity (lam : Wt) (hd : DominantIntegral cartan Δ lam) (i : Fin 2) :
    vermaMultiplicity cartan Δ (dominantWallWordObject lam hd i).property =
      fullOrbitMultiplicity lam+(Finsupp.single lam 1+Finsupp.single (orbitWeight lam (firstWallIndex i)) 1) := by
  let J := centralCategoryToO cartan Δ (Center.centralCharacter cartan Δ lam)
  let V := orbitVerma cartan Δ lam (weylElement 0)
  have hV : objCharacter cartan Δ (J.obj V) = listCharacter cartan Δ lam [weylElement 0] := by
    rw [listCharacter,List.map_singleton,List.sum_singleton]
    exact objCharacter_blockVerma cartan Δ (Center.centralCharacter cartan Δ lam)
      (orbitWeight lam 0) (AlgHom.ext (Center.centralCharacter_weyl_dotAction cartan Δ (weylElement 0) lam))
  have hX := word_listCharacter cartan Δ lam hd ([i,1-i,i].map simpleIndex) V [weylElement 0] hV
  let l := finiteWallExpand [i,1-i,i] [0]
  have hl : TranslationWallWord.expand cartan Δ ([i,1-i,i].map simpleIndex) [weylElement 0] = l.map weylElement :=
    expand_eq_finiteWallExpand [i,1-i,i] [0]
  rw [hl] at hX
  let b := vermaCharacterBasis cartan Δ
  let z (j : Fin 6) := Finsupp.single (orbitWeight lam j) (1:ℤ)
  have hlist (l : List (Fin 6)) : b.repr (listCharacter cartan Δ lam (l.map weylElement)) = (l.map z).sum := by
    induction l with
    | nil => simp [listCharacter]
    | cons j l ih =>
      change b.repr (b (orbitWeight lam j)+listCharacter cartan Δ lam (l.map weylElement)) = z j+(l.map z).sum
      rw [map_add,Basis.repr_self,ih]
  have hcast (Y : Sl3Category) :
      vermaMultiplicity cartan Δ Y.property = b.repr (objCharacter cartan Δ Y) := rfl
  have hc : objCharacter cartan Δ (dominantWallWordObject lam hd i) =
      listCharacter cartan Δ lam (l.map weylElement) := hX
  rw [hcast,hc,hlist]
  have hperm := ((dominant_expansion_perm i).map z).sum_eq
  have hf : ((List.finRange 6).map z).sum = fullOrbitMultiplicity lam := by
    rw [← List.sum_toFinset z (List.nodup_finRange 6),List.toFinset_finRange]
    rfl
  rw [List.map_append,List.sum_append,hf] at hperm
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hperm
  have hz₀ : z 0 = Finsupp.single lam 1 := by
    change Finsupp.single (Center.dotAction cartan Δ (weylElement 0).val lam) (1:ℤ) = _
    rw [show weylElement (0:Fin 6)= (1:Weyl) from rfl,OneMemClass.coe_one,Center.dotAction_one]
  rw [hz₀] at hperm
  exact hperm

/-- The direct sum in the type A2 exercise, for either reduced expression and any integral dominant label. -/
theorem dominantWallWord_projective_sum (lam : Wt) (hd : DominantIntegral cartan Δ lam) (i : Fin 2) :
    Nonempty ((dominantWallWordObject lam hd i).obj ≃ₗ[U]
      ((P cartan Δ (orbitWeight lam 5)).obj × (P cartan Δ (orbitWeight lam (firstWallIndex i))).obj)) := by
  let X := dominantWallWordObject lam hd i
  let μ := orbitWeight lam 5
  let ν := orbitWeight lam (firstWallIndex i)
  letI : Projective X := dominantWallWord_projective lam hd i
  obtain ⟨F⟩ := CategoryO.projective_has_vermaFiltration cartan Δ X
  let τ := Chevalley.rootAntiInvolution cartan Δ
  let hτ := Chevalley.rootAntiInvolution_cartan cartan Δ
  let S := NativeVermaExtensions.simpleObj cartan Δ μ
  have hX := dominantWallWord_multiplicity lam hd i
  have hp := antidominantProjective_multiplicity lam hd
  have hμ : 0 < vermaMultiplicity cartan Δ X.property μ := by
    rw [hX,fullOrbitMultiplicity,Finsupp.add_apply,Finsupp.add_apply,Finsupp.finset_sum_apply]
    have hsum : 0 < ∑ k : Fin 6, (Finsupp.single (orbitWeight lam k) (1:ℤ)) μ := by
      apply Finset.sum_pos'
      · intro k _
        simp only [Finsupp.single_apply]
        split_ifs <;> omega
      · exact ⟨5,Finset.mem_univ _,by simp [μ]⟩
    have hnon (a : Wt) : 0 ≤ (Finsupp.single a (1:ℤ)) μ := by
      simp only [Finsupp.single_apply]
      split_ifs <;> omega
    have h₀ := hnon lam
    have h₁ := hnon (orbitWeight lam (firstWallIndex i))
    omega
  have hF : 0 < F.multiplicity μ := by
    rw [F.vermaMultiplicity_eq_vector cartan Δ X.property,F.multiplicityVector_apply] at hμ
    exact_mod_cast hμ
  let e := TranslationRootCosetSingleWall.antidominantDualVermaIso cartan Δ μ (lastLabel_antidominant lam hd)
  have hdim : finrank ℂ (X ⟶ S) = F.multiplicity μ :=
    (Linear.homCongr ℂ (Iso.refl X) e.symm).finrank_eq.trans
      (StandardFiltration.finrank_hom_dualVerma_eq_multiplicity cartan Δ τ hτ X F μ)
  obtain ⟨q,hq⟩ : ∃ q : X ⟶ S, q ≠ 0 := by
    by_contra h
    letI : Subsingleton (X ⟶ S) := subsingleton_of_forall_eq 0 (fun f => by
      by_contra hf
      exact h ⟨f,hf⟩)
    rw [finrank_zero_of_subsingleton] at hdim
    omega
  obtain ⟨Y,hY,⟨d⟩,he⟩ := split_cover_of_simple_quotient cartan Δ X μ q hq
  letI := hY
  have hv : vermaMultiplicity cartan Δ Y.property = Finsupp.single lam 1+Finsupp.single ν 1 :=
    add_left_cancel ((he.symm.trans hX).trans (congrArg (· + (Finsupp.single lam 1+Finsupp.single ν 1)) hp.symm))
  have hn : lam ≠ ν := by
    intro h
    have h' : Center.dotAction cartan Δ (weylElement 0).val lam = Center.dotAction cartan Δ (weylElement (firstWallIndex i)).val lam := by
      simpa only [ν,orbitWeight,show weylElement (0:Fin 6) = (1:Weyl) from rfl,OneMemClass.coe_one,Center.dotAction_one] using h
    have h'' := weylElement_injective (dominant_weylDot_injective cartan Δ hd h')
    fin_cases i <;> contradiction
  obtain ⟨f⟩ := projective_equiv_of_two_standard_terms cartan Δ Y lam ν hn
    (dominantProjective_multiplicity lam hd) (firstWallProjective_multiplicity lam hd i) hv
  exact ⟨d.trans (LinearEquiv.prodCongr (LinearEquiv.refl U _) f)⟩

end BGG.Examples.Sl3