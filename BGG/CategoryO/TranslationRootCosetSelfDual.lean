import BGG.CategoryO.TranslationRootCosetWallChainSplit
import BGG.CategoryO.ProjectiveSelfDualConverse

/-! Self-duality of the actual projective cover at every antidominant highest weight. -/

noncomputable section

namespace BGG.TranslationRootCosetSingleWall

open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetUpperClosure Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K)

local notation "ρ" => Center.rho H Δ
local notation "ξ" => lam + Center.rho H Δ
local notation "G" => rootCosetStabilizer H (lam + Center.rho H Δ)
local notation "O" => CategoryO K L H (nPos H Δ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

/-- In the regular antidominant case the projective cover is injective by an actual chain of wall crossings. -/
theorem regular_antidominant_cover_injective (B : (rationalPairing H).Base)
    (C : (system H (lam+ρ)).Base)
    (hreg : ∀ j : C.support, ∃ n : ℕ, 0<n ∧ ξ ((rootSystem H).coroot j.val.val) = (n:K))
    (ha : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0<n → ξ ((rootSystem H).coroot a) ≠ (n:K)) :
    Injective (ProjectiveClassification.P H Δ lam) := by
  obtain ⟨μ,hdom,hχ,hq⟩ := Verma.exists_shiftedDominant_in_joint_fiber H Δ lam
  obtain ⟨d,hd,he⟩ := (Verma.central_and_coset_eq_iff_stabilizer_dot H Δ μ lam).mp ⟨hχ,hq⟩
  have hd' : d ∈ rootCosetStabilizer H (lam+ρ) := by rwa [rootCosetStabilizer_add_rho H Δ]
  let g : G := ⟨d,hd'⟩
  have hg : Verma.ShiftedDominant H Δ (Center.dotAction H Δ g.val lam) := he.symm ▸ hdom
  obtain ⟨start⟩ := initial_wallChain H Δ lam g hg ha
  obtain ⟨a,hae⟩ := exists_ambientWord H Δ lam C g⁻¹
  have hend := wallChain_of_word H Δ lam B C hreg g start a
  rw [hae,mul_inv_cancel] at hend
  obtain ⟨s⟩ := hend
  exact wallChain_cover_injective H Δ lam B ha s

/-- An injective regular antidominant cover translates to an injective object
having the singular antidominant cover as an actual direct summand. -/
theorem antidominant_cover_injective (B : (rationalPairing H).Base)
    (ha : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0<n → ξ ((rootSystem H).coroot a) ≠ (n:K)) :
    Injective (ProjectiveClassification.P H Δ lam) := by
  obtain ⟨l,h,C,hF,hreg,hl⟩ := exists_regular_antidominant_source H Δ lam ha
  have hregCover := regular_antidominant_cover_injective H Δ l B C hreg hl
  let χ := Center.centralCharacter H Δ l
  let ψ := Center.centralCharacter H Δ lam
  let J := centralCategoryToO H Δ χ
  let I := centralCategoryToO H Δ ψ
  let h' := TranslationAdjunction.reverseCompatible H Δ l lam h
  let T := translation H Δ l lam h
  let R := translation H Δ lam l h'
  let a : T ⊣ R := TranslationAdjunction.adjunction H Δ l lam h h'
  let b : R ⊣ T := TranslationAdjunction.adjunction H Δ lam l h' h
  letI : R.IsRightAdjoint := a.isRightAdjoint
  letI : T.IsLeftAdjoint := a.isLeftAdjoint
  letI : J.IsRightAdjoint := (CentralProjectionHom.projectionLeft H Δ χ).isRightAdjoint
  letI : (projection H Δ ψ).IsRightAdjoint := (CentralProjectionHom.projectionRight H Δ ψ).isRightAdjoint
  letI : (projection H Δ ψ).IsLeftAdjoint := (CentralProjectionHom.projectionLeft H Δ ψ).isLeftAdjoint
  let Q := centralProjective H Δ χ l rfl
  let Z := I.obj (T.obj Q)
  have hQ : Injective Q := (J).injective_of_map_injective hregCover
  have hZ : Injective Z := (CentralProjectionHom.projectionLeft H Δ ψ).map_injective _
    (b.map_injective Q hQ)
  letI : Projective Z := (CentralProjectionHom.projectionRight H Δ ψ).map_projective _
    (TranslationHomological.translation_projective H Δ l lam h Q (centralProjective_projective H Δ χ l rfl))
  let g : rootCosetStabilizer H (l+ρ) := 1
  let w := label H Δ l g
  let X := centralSimple H Δ χ l rfl
  let S := NativeVermaExtensions.simpleObj H Δ lam
  let q := centralCoverMap H Δ χ l rfl
  have hg := unit_upperWalls H Δ l lam hl
  have hn := (nonzero_iff_upperWalls H Δ l lam B h C hF g).mpr hg
  obtain ⟨e⟩ := TranslationRootCosetSurvival.survives H Δ B l lam h C hF w
    ((TranslationRootCosetSurvival.nonzero_iff H Δ B l lam h C hF w).mp hn)
  have hx : X = orbitSimple H Δ l w := by
    unfold X orbitSimple
    have he : Center.dotAction H Δ w.val l = l := Center.dotAction_one H Δ l
    congr
    exact he.symm
  have hs : I.obj (orbitSimple H Δ lam w) = S := by
    unfold orbitSimple S
    have he : Center.dotAction H Δ w.val lam = lam := Center.dotAction_one H Δ lam
    change NativeVermaExtensions.simpleObj H Δ (Center.dotAction H Δ w.val lam) = _
    rw [he]
  let p : Z ⟶ S := (I).map (T.map q) ≫ (I.mapIso (T.mapIso (eqToIso hx) ≪≫ e)).hom ≫ (eqToIso hs).hom
  letI : I.IsLeftAdjoint := (CentralProjectionHom.projectionRight H Δ ψ).isLeftAdjoint
  letI : Epi p := by dsimp only [p,q]; infer_instance
  have hsur : Function.Surjective p.hom := (categoryO_epi_iff_surjective H (nPos H Δ) p).mp inferInstance
  obtain ⟨f,hf⟩ := Reciprocity.projective_surjects_cover H Δ Z lam p hsur
  let P := ProjectiveClassification.P H Δ lam
  letI : Projective P := ProjectiveClassification.P_projective H Δ lam
  letI : Epi f := (categoryO_epi_iff_surjective H (nPos H Δ) f).mpr hf
  obtain ⟨i,hi⟩ := Projective.factors (𝟙 P) f
  let r : Retract P Z := ⟨i,f,hi⟩
  letI : Injective Z := hZ
  exact r.injective

/-- Humphreys 7.16(a): the actual antidominant projective is self-dual for arbitrary highest weights. -/
theorem antidominant_cover_self_dual (B : (rationalPairing H).Base)
    (ha : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0<n → ξ ((rootSystem H).coroot a) ≠ (n:K)) :
    Nonempty ((CategoryODuality.chevalleyEquivalence H Δ).functor.obj
      (Opposite.op (ProjectiveClassification.P H Δ lam)) ≅ ProjectiveClassification.P H Δ lam) :=
  AntidominantProjectiveDuality.self_dual_of_injective H Δ lam ha
    (antidominant_cover_injective H Δ lam B ha)

/-- The actual projective cover is self-dual exactly at an antidominant weight. -/
theorem projective_self_dual_iff (B : (rationalPairing H).Base) :
    Nonempty ((CategoryODuality.chevalleyEquivalence H Δ).functor.obj
      (Opposite.op (ProjectiveClassification.P H Δ lam)) ≅ ProjectiveClassification.P H Δ lam) ↔
    ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0<n → ξ ((rootSystem H).coroot a) ≠ (n:K) :=
  ⟨ProjectiveSelfDualConverse.antidominant_of_self_dual H Δ lam,antidominant_cover_self_dual H Δ lam B⟩

end BGG.TranslationRootCosetSingleWall

