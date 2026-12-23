import BGG.CategoryO.TranslationRootCosetFiberUniqueness
import BGG.CategoryO.TranslationReverseProjective

/-! Actual projective covers under reverse translation in compatible relative faces. -/

noncomputable section

namespace BGG.TranslationRootCosetProjective

open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFaceSign TranslationRootCosetFacet TranslationRootCosetSurvival
open TranslationRootCosetUpperClosure TranslationReverseProjective Verma.FiniteSimpleRationalNorm
open TranslationReverseVerma
open scoped Classical

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam mu : H →ₗ[K] K)

local notation "ρ" => Center.rho H Δ
local notation "G" => rootCosetStabilizer H (lam + Center.rho H Δ)
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "P" => system H (lam + Center.rho H Δ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

/-- An ambient label that agrees with an integral-group label at the target belongs
to the same integral subgroup. -/
theorem mem_of_target_eq (h : Center.IntegralWeight H Δ (mu-lam)) (g : G) (t : W)
    (he : Center.dotAction H Δ t.val mu = Center.dotAction H Δ g.val mu) :
    t.val ∈ G := by
  let w := label H Δ lam g
  let d := w⁻¹*t
  have he' : t.val • (mu+ρ) = w.val • (mu+ρ) := sub_left_inj.mp he
  have hd : d.val • (mu+ρ) = mu+ρ := by
    change (w.val⁻¹*t.val) • (mu+ρ) = mu+ρ
    rw [mul_smul,he',inv_smul_smul]
  have hg : d.val ∈ rootCosetStabilizer H (mu+ρ) := by
    refine ⟨d.property,?_⟩
    change d.val • (mu+ρ)-(mu+ρ) ∈ rootLattice H
    rw [hd,sub_self]
    exact (rootLattice H).zero_mem
  have hdiff : (mu+ρ)-(lam+ρ) = mu-lam := by abel
  have hG := rootCosetStabilizer_eq_of_compatible H Δ (lam+ρ) (mu+ρ) (hdiff.symm ▸ h)
  rw [← hG] at hg
  have ht := (G).mul_mem g.property hg
  change w.val * (w.val⁻¹*t.val) ∈ G at ht
  simpa only [← mul_assoc,mul_inv_cancel,one_mul] using ht

/-- Each actual target orbit weight has exactly one surviving source weight. -/
theorem existsUnique_surviving_weight (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (P).Base) (hf : InFace H Δ lam mu C) (g : G) :
    ∃! η : H →ₗ[K] K, ∃ v : G, η = Center.dotAction H Δ v.val lam ∧
      Center.dotAction H Δ v.val mu = Center.dotAction H Δ g.val mu ∧ upperWalls H Δ lam mu v := by
  letI := Center.rootAutomorphism_finite (rootSystem H)
  letI : PartialOrder (H →ₗ[K] K) := rootWeightOrder Δ
  let F : Set (H →ₗ[K] K) := {η | ∃ v : W, η = Center.dotAction H Δ v.val lam ∧
    Center.dotAction H Δ v.val mu = Center.dotAction H Δ g.val mu}
  have hF : F.Finite := (Set.finite_range (fun v : W => Center.dotAction H Δ v.val lam)).subset (by
    rintro _ ⟨v,rfl,_⟩
    exact ⟨v,rfl⟩)
  have hne : F.Nonempty := ⟨Center.dotAction H Δ g.val lam,label H Δ lam g,rfl,rfl⟩
  obtain ⟨η,⟨v,hη,hvg⟩,hmin⟩ := hF.exists_minimal hne
  let j : G := ⟨v.val,mem_of_target_eq H Δ lam mu h g v hvg⟩
  have hv : MaximalInFiber H Δ lam mu (label H Δ lam j) := by
    intro w hlink he
    have hmem : Center.dotAction H Δ w.val lam ∈ F := ⟨w,rfl,he.trans hvg⟩
    have hlo : Center.dotAction H Δ w.val lam ≤ η := hη.symm ▸ Verma.strongLinkage_weightLE H Δ hlink
    exact (le_antisymm hlo (hmin hmem hlo)).trans hη
  have hju := upperWalls_of_maximal H Δ lam mu j hv
  refine ⟨η,⟨j,hη,hvg,hju⟩,?_⟩
  rintro θ ⟨t,rfl,htg,htu⟩
  exact (source_eq_of_common_target H Δ lam mu h C hf t j htu hju (htg.trans hvg.symm)).trans hη.symm

/-- The reverse translated projective has a one-dimensional Hom to the selected
source simple, and zero Hom to simples of every other highest weight. -/
theorem finrank_hom_simple (B : (rationalPairing H).Base)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base) (hf : InFace H Δ lam mu C)
    (g : G) (hg : upperWalls H Δ lam mu g) (t : W) :
    let ν := Center.dotAction H Δ g.val mu
    let Q := centralProjective H Δ (Center.centralCharacter H Δ mu) ν
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam g) mu))
    let T' := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
    finrank K (T'.obj Q ⟶ orbitSimple H Δ lam t) =
      if Center.dotAction H Δ g.val lam = Center.dotAction H Δ t.val lam then 1 else 0 := by
  let w := label H Δ lam g
  let ν := Center.dotAction H Δ g.val mu
  let η := Center.dotAction H Δ g.val lam
  let ξt := Center.dotAction H Δ t.val mu
  let ψ := Center.centralCharacter H Δ mu
  let Q := centralProjective H Δ ψ ν (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
  let h' := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let T := translation H Δ lam mu h
  let T' := translation H Δ mu lam h'
  let S := orbitSimple H Δ lam t
  let J := centralCategoryToO H Δ ψ
  letI : J.Additive := { map_add := rfl }
  let a : T' ⊣ T := TranslationAdjunction.adjunction H Δ mu lam h' h
  change finrank K (T'.obj Q ⟶ S) = _
  refine (linearAdjointHom (K := K) a Q S).finrank_eq.trans
    ((inclusionHom H Δ ψ Q (T.obj S)).finrank_eq.trans ?_)
  have nonzeroObj (ω : H →ₗ[K] K) : ¬ IsZero (NativeVermaExtensions.simpleObj H Δ ω) := by
    intro hz
    have he := congrArg (fun f => f.hom.hom)
      ((IsZero.iff_id_eq_zero (NativeVermaExtensions.simpleObj H Δ ω)).mp hz)
    exact Verma.simpleGenerator_ne_zero H Δ ω
      (DFunLike.congr_fun he (Verma.simpleGenerator H Δ ω))
  have blockedZero_of_zero (Y : CentralCategory H Δ ψ) (hz : IsZero (J.obj Y)) : IsZero Y := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply J.map_injective
    calc
      J.map (𝟙 Y) = 𝟙 (J.obj Y) := J.map_id Y
      _ = 0 := (IsZero.iff_id_eq_zero _).mp hz
      _ = J.map 0 := (J.map_zero _ _).symm
  obtain hz | hiso := TranslationRootCosetEquivalence.isZero_or_simple H Δ B lam mu h C hf t
  · have hne : η ≠ Center.dotAction H Δ t.val lam := by
      intro he
      have hs := orbitSimple_eq_of_weight H Δ lam w t he
      have hz' : IsZero (T.obj (orbitSimple H Δ lam w)) := by
        rw [hs]
        exact blockedZero_of_zero (T.obj S) hz
      exact (nonzero_iff_upperWalls H Δ lam mu B h C hf g).mpr hg hz'
    letI : Subsingleton (J.obj Q ⟶ J.obj (T.obj S)) := ⟨fun f g => hz.eq_of_tgt f g⟩
    change finrank K (J.obj Q ⟶ J.obj (T.obj S)) = if η=Center.dotAction H Δ t.val lam then 1 else 0
    rw [finrank_zero_of_subsingleton,if_neg hne]
  · obtain ⟨e⟩ := hiso
    have hnon : ¬ IsZero (T.obj S) := by
      intro hz
      exact nonzeroObj ξt ((J.map_isZero hz).of_iso e.symm)
    have heq : (ν=ξt) ↔ (η=Center.dotAction H Δ t.val lam) := by
      constructor
      · intro hν
        let j : G := ⟨t.val,mem_of_target_eq H Δ lam mu h g t hν.symm⟩
        have hu : upperWalls H Δ lam mu j :=
          (nonzero_iff_upperWalls H Δ lam mu B h C hf j).mp hnon
        exact source_eq_of_common_target H Δ lam mu h C hf g j hg hu hν
      · exact dot_eq_target_of_source H Δ lam mu C hf w t
    have hd :
        finrank K (J.obj Q ⟶ J.obj (T.obj S)) =
          finrank K (ProjectiveClassification.P H Δ ν ⟶ NativeVermaExtensions.simpleObj H Δ ξt) :=
      (Linear.homCongr K (Iso.refl (J.obj Q)) e).finrank_eq
    refine hd.trans ((ProjectiveHom.finrank_P_hom_simple H Δ ν ξt).trans ?_)
    change (if ν=ξt then 1 else 0) = (if η=Center.dotAction H Δ t.val lam then 1 else 0)
    by_cases hν : ν=ξt
    · simp only [if_pos hν, if_pos (heq.mp hν)]
    · simp only [if_neg hν, if_neg (fun h => hν (heq.mpr h))]

/-- Humphreys 7.11: the actual reverse translation of the target projective cover
is the projective cover at the unique surviving source weight. -/
theorem projective_iso (B : (rationalPairing H).Base)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base) (hf : InFace H Δ lam mu C)
    (g : G) (hg : upperWalls H Δ lam mu g) :
    let w := label H Δ lam g
    let ν := Center.dotAction H Δ g.val mu
    let η := Center.dotAction H Δ g.val lam
    let Q := centralProjective H Δ (Center.centralCharacter H Δ mu) ν
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
    let Q' := centralProjective H Δ (Center.centralCharacter H Δ lam) η
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))
    let T' := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
    Nonempty (T'.obj Q ≅ Q') := by
  let w := label H Δ lam g
  let ν := Center.dotAction H Δ g.val mu
  let ψ := Center.centralCharacter H Δ mu
  let hν : Center.centralCharacter H Δ ν = ψ := AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu)
  let Q := centralProjective H Δ ψ ν hν
  let h' := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let T' := translation H Δ mu lam h'
  let A := T'.obj Q
  have hA : Projective A := TranslationHomological.translation_projective H Δ mu lam h'
    Q (centralProjective_projective H Δ ψ ν hν)
  exact projective_iso_of_simple_hom_dimensions H Δ lam A hA w (finrank_hom_simple H Δ lam mu B h C hf g hg)

end BGG.TranslationRootCosetProjective

