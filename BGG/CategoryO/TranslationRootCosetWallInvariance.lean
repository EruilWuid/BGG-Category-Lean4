import BGG.CategoryO.TranslationRootCosetWallMultiplicity
import BGG.CategoryO.TranslationRootCosetCompatibleWall

/-! Multiplicity of a surviving simple is constant along actual relative wall pairs. -/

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
set_option maxHeartbeats 4500000

/-- The actual wall reflection is involutive in the ambient integral subgroup. -/
theorem reflection_sq (C : (P).Base) (i : C.support) :
    reflection H Δ lam C i * reflection H Δ lam C i = 1 := by
  apply Subtype.ext
  change RootPairing.Equiv.reflection (rootSystem H) i.val.val *
    RootPairing.Equiv.reflection (rootSystem H) i.val.val = 1
  simpa only [RootPairing.Equiv.reflection_inv] using
    inv_mul_cancel (RootPairing.Equiv.reflection (rootSystem H) i.val.val)

/-- Forward translation preserves the actual multiplicity at a surviving simple,
for arbitrary source modules in the actual central block. -/
theorem multiplicity_preserved (B : (rationalPairing H).Base)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base) (hf : InFace H Δ lam mu C)
    (g : G) (hg : upperWalls H Δ lam mu g)
    (X : CentralCategory H Δ (Center.centralCharacter H Δ lam)) :
    characterMultiplicity H Δ X.property.1 (Center.dotAction H Δ g.val lam) =
      characterMultiplicity H Δ ((translation H Δ lam mu h).obj X).property.1
        (Center.dotAction H Δ g.val mu) := by
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let η := Center.dotAction H Δ g.val lam
  let ν := Center.dotAction H Δ g.val mu
  let w := label H Δ lam g
  let hη : Center.centralCharacter H Δ η = χ := AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam)
  let hν : Center.centralCharacter H Δ ν = ψ := AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu)
  let p := centralProjective H Δ ψ ν hν
  let q := centralProjective H Δ χ η hη
  let h' := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let T := translation H Δ lam mu h
  let R := translation H Δ mu lam h'
  let a : R ⊣ T := TranslationAdjunction.adjunction H Δ mu lam h' h
  obtain ⟨e⟩ := TranslationRootCosetProjective.projective_iso H Δ lam mu B h C hf g hg
  let d : R.obj p ≅ q := e
  have hd := (Linear.homCongr K d.symm (Iso.refl X)).finrank_eq.trans
    (linearAdjointHom (K := K) a p X).finrank_eq
  exact (projective_hom_multiplicity H Δ χ η hη X).symm.trans
    ((congrArg (fun n : ℕ => (n:ℤ)) hd).trans (projective_hom_multiplicity H Δ ψ ν hν (T.obj X)))

/-- In a genuine compatible single-wall pair, adjacent source Vermas have equal
multiplicity at every simple that survives the forward translation. -/
theorem neighbor_multiplicity_eq (B : (rationalPairing H).Base)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base) (hf : InFace H Δ lam mu C)
    (i : C.support)
    (hi : (mu+ρ) ((rootSystem H).coroot i.val.val) = 0)
    (hu : ∀ j : C.support, (mu+ρ) ((rootSystem H).coroot j.val.val)=0 → j=i)
    (hr : (lam+ρ) ((rootSystem H).coroot i.val.val) ≠ 0)
    (g : G) (hg : upperWalls H Δ lam mu g) (w : G) :
    let η := Center.dotAction H Δ g.val lam
    let v := w*reflection H Δ lam C i
    characterMultiplicity H Δ (Verma.isInCategoryO H Δ (Center.dotAction H Δ w.val lam)) η =
      characterMultiplicity H Δ (Verma.isInCategoryO H Δ (Center.dotAction H Δ v.val lam)) η := by
  let s := reflection H Δ lam C i
  let η := Center.dotAction H Δ g.val lam
  let ν := Center.dotAction H Δ g.val mu
  let m (r : G) := characterMultiplicity H Δ (Verma.isInCategoryO H Δ (Center.dotAction H Δ r.val lam)) η
  change m w = m (w*s)
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let h' := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let T := translation H Δ lam mu h
  let R := translation H Δ mu lam h'
  let J := centralCategoryToO H Δ χ
  let I := centralCategoryToO H Δ ψ
  letI : T.IsLeftAdjoint := (TranslationAdjunction.adjunction H Δ lam mu h h').isLeftAdjoint
  letI : T.IsRightAdjoint := (TranslationAdjunction.adjunction H Δ mu lam h' h).isRightAdjoint
  obtain ⟨_,⟨a,_,haw,ha⟩,_⟩ := existsUnique_surviving_weight H Δ lam mu h C hf w
  let νa := Center.dotAction H Δ a.val mu
  let A := blockVerma H Δ ψ νa (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam a) mu))
  let N := R.obj A
  obtain ⟨f,p,hinj,hsur,hex,_⟩ := reverse_verma_sequence H Δ lam mu B h C hf i hi hu hr a ha
  have hsum : characterMultiplicity H Δ N.property.1 η = m (a*s) + m a :=
    multiplicity_add_of_exact H Δ
      (Verma.isInCategoryO H Δ (Center.dotAction H Δ (a*s).val lam)) N.property.1
      (Verma.isInCategoryO H Δ (Center.dotAction H Δ a.val lam)) f p hinj hsur hex η
  have hPreserve : characterMultiplicity H Δ N.property.1 η =
      characterMultiplicity H Δ (T.obj N).property.1 ν :=
    multiplicity_preserved H Δ lam mu B h C hf g hg N
  obtain ⟨F,hF⟩ := exists_block_characterMap H Δ χ ψ T
  have hfwd (r : G) : F (vermaCharacterBasis H Δ (Center.dotAction H Δ r.val lam)) =
      vermaCharacterBasis H Δ (Center.dotAction H Δ r.val mu) := by
    let W := blockVerma H Δ χ (Center.dotAction H Δ r.val lam)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam r) lam))
    obtain ⟨e⟩ := TranslationRootCosetVerma.translated_verma H Δ B lam mu h C hf (label H Δ lam r)
    exact (congrArg F (objCharacter_blockVerma H Δ χ _ _).symm).trans
      ((hF W).trans ((objCharacter_eq_of_iso H Δ (I.mapIso e)).trans (objCharacter_blockVerma H Δ ψ _ _)))
  have hz : objCharacter H Δ (I.obj (T.obj N)) =
      vermaCharacterBasis H Δ νa + vermaCharacterBasis H Δ νa := by
    have hp := congrArg F (reverse_verma_character H Δ lam mu B h C hf i hi hu hr a ha)
    rw [hF,map_add,hfwd a,hfwd (a*s)] at hp
    have ht : Center.dotAction H Δ (a*s).val mu = νa := paired_target H Δ lam mu C i hi a
    rw [ht] at hp
    exact hp
  have hz' := congrArg ((simpleCharacterBasis H Δ).coord ν) hz
  let k := (simpleCharacterBasis H Δ).coord ν (vermaCharacterBasis H Δ νa)
  have hdouble : characterMultiplicity H Δ (T.obj N).property.1 ν = k+k := by
    rw [map_add] at hz'
    exact hz'
  let X := blockVerma H Δ χ (Center.dotAction H Δ a.val lam)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam a) lam))
  have hX : m a = characterMultiplicity H Δ (T.obj X).property.1 ν :=
    multiplicity_preserved H Δ lam mu B h C hf g hg X
  have hka : characterMultiplicity H Δ (T.obj X).property.1 ν = k := by
    have he := (hF X).symm
    rw [objCharacter_blockVerma,hfwd a] at he
    exact congrArg ((simpleCharacterBasis H Δ).coord ν) he
  have hp : m a = m (a*s) := by omega
  rcases (fiber_iff H Δ lam mu h C hf i hi hu a w).mp haw.symm with rfl | hw
  · exact hp
  · rw [hw,mul_assoc,reflection_sq H Δ lam C i,mul_one]
    exact hp.symm

end BGG.TranslationRootCosetSingleWall

