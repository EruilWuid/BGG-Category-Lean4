import BGG.CategoryO.TranslationRootCosetAntidominantFlag

/-! Exact wall action on standards, projectives, and restricted duality in a joint block. -/

noncomputable section

namespace BGG.TranslationRootCosetSingleWall

open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors
open TranslationRootCosetFacet TranslationRootCosetUpperClosure TranslationRootCosetProjective
open TranslationVermaFiltration TranslationCharacters Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam mu : H →ₗ[K] K)

local notation "ρ" => Center.rho H Δ
local notation "χ" => Center.centralCharacter H Δ lam
local notation "ψ" => Center.centralCharacter H Δ mu
local notation "P" => system H (lam + Center.rho H Δ)
local notation "G" => rootCosetStabilizer H (lam + Center.rho H Δ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

/-- The actual orbit Verma in the source central category. -/
def sourceVerma (g : G) : CentralCategory H Δ χ :=
  blockVerma H Δ χ (Center.dotAction H Δ g.val lam)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam g) lam))

/-- The actual simultaneous target orbit Verma. -/
def targetVerma (g : G) : CentralCategory H Δ ψ :=
  blockVerma H Δ ψ (Center.dotAction H Δ g.val mu)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam g) mu))

/-- Equal actual highest weights give equal target Verma objects. -/
theorem targetVerma_eq (g a : G) (he : Center.dotAction H Δ g.val mu = Center.dotAction H Δ a.val mu) :
    targetVerma H Δ lam mu g = targetVerma H Δ lam mu a := by
  unfold targetVerma
  congr

/-- Every actual wall crossing of a Verma in the joint block has the two indicated Verma characters. -/
theorem wall_verma_character (B : (rationalPairing H).Base)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base) (hf : InFace H Δ lam mu C)
    (i : C.support) (hi : (mu+ρ) ((rootSystem H).coroot i.val.val)=0)
    (hu : ∀ j : C.support, (mu+ρ) ((rootSystem H).coroot j.val.val)=0 → j=i)
    (hr : (lam+ρ) ((rootSystem H).coroot i.val.val) ≠ 0) (g : G) :
    objCharacter H Δ ((centralCategoryToO H Δ χ).obj
      ((wallCrossing H Δ lam mu h).obj (sourceVerma H Δ lam g))) =
      vermaCharacterBasis H Δ (Center.dotAction H Δ g.val lam) +
        vermaCharacterBasis H Δ (Center.dotAction H Δ (g*reflection H Δ lam C i).val lam) := by
  let T' := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
  let J := centralCategoryToO H Δ χ
  let s := reflection H Δ lam C i
  obtain ⟨_,⟨a,_,hag,ha⟩,_⟩ := existsUnique_surviving_weight H Δ lam mu h C hf g
  obtain ⟨e⟩ := wallCrossing_verma_iso H Δ lam mu B h C hf (label H Δ lam g)
  let e' : (wallCrossing H Δ lam mu h).obj (sourceVerma H Δ lam g) ≅ T'.obj (targetVerma H Δ lam mu g) := e
  let d := e' ≪≫ T'.mapIso (eqToIso (targetVerma_eq H Δ lam mu g a hag.symm))
  refine (objCharacter_eq_of_iso H Δ (J.mapIso d)).trans ?_
  have hC := reverse_verma_character H Δ lam mu B h C hf i hi hu hr a ha
  change objCharacter H Δ (J.obj (T'.obj (targetVerma H Δ lam mu a))) =
    vermaCharacterBasis H Δ (Center.dotAction H Δ a.val lam) +
    vermaCharacterBasis H Δ (Center.dotAction H Δ (a*s).val lam) at hC
  rcases (fiber_iff H Δ lam mu h C hf i hi hu a g).mp hag.symm with rfl | hg
  · exact hC
  · rw [hg,mul_assoc,reflection_sq H Δ lam C i,mul_one,add_comm]
    exact hC

/-- The actual wall crossing is exact, as the composite of the mutually adjoint translations. -/
theorem wall_exact (h : Center.IntegralWeight H Δ (mu-lam)) :
    PreservesFiniteLimits (wallCrossing H Δ lam mu h) ∧
      PreservesFiniteColimits (wallCrossing H Δ lam mu h) := by
  let h' := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let T := translation H Δ lam mu h
  let R := translation H Δ mu lam h'
  let a : T ⊣ R := TranslationAdjunction.adjunction H Δ lam mu h h'
  let b : R ⊣ T := TranslationAdjunction.adjunction H Δ mu lam h' h
  letI : T.IsLeftAdjoint := a.isLeftAdjoint
  letI : T.IsRightAdjoint := b.isRightAdjoint
  letI : R.IsLeftAdjoint := b.isLeftAdjoint
  letI : R.IsRightAdjoint := a.isRightAdjoint
  exact ⟨inferInstanceAs (PreservesFiniteLimits (T ⋙ R)),inferInstanceAs (PreservesFiniteColimits (T ⋙ R))⟩

/-- Wall crossing preserves genuine projective objects. -/
theorem wall_projective (h : Center.IntegralWeight H Δ (mu-lam))
    (X : CentralCategory H Δ χ) (hx : Projective X) :
    Projective ((wallCrossing H Δ lam mu h).obj X) :=
  TranslationHomological.translation_projective H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
    ((translation H Δ lam mu h).obj X) (TranslationHomological.translation_projective H Δ lam mu h X hx)

/-- Wall crossing preserves genuine Verma filtrations. -/
theorem wall_vermaFlag (h : Center.IntegralWeight H Δ (mu-lam))
    (X : CentralCategory H Δ χ) (FX : VermaFiltration (M := X.obj) H Δ) :
    Nonempty (VermaFiltration (M := ((wallCrossing H Δ lam mu h).obj X).obj) H Δ) := by
  obtain ⟨F⟩ := TranslationRootCosetFlag.translation_flag H Δ lam mu h X FX
  exact TranslationRootCosetFlag.translation_flag H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
    ((translation H Δ lam mu h).obj X) F

/-- Wall crossing preserves self-duality for every actual source object. -/
theorem wall_self_dual (τ : LieAntiInvolution K L) (hτ : ∀ a : H, τ.toLinearMap a = a)
    (h : Center.IntegralWeight H Δ (mu-lam)) (X : CentralCategory H Δ χ)
    (he : Nonempty ((CentralDuality.blockFunctor H Δ τ hτ χ).obj (Opposite.op X) ≅ X)) :
    let Z := (wallCrossing H Δ lam mu h).obj X
    Nonempty ((CentralDuality.blockFunctor H Δ τ hτ χ).obj (Opposite.op Z) ≅ Z) := by
  obtain ⟨e⟩ := he
  let h' := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let T := translation H Δ lam mu h
  let R := translation H Δ mu lam h'
  let f := (TranslationDuality.translationDualIso H Δ τ hτ lam mu h).app (Opposite.op X)
  let g := (TranslationDuality.translationDualIso H Δ τ hτ mu lam h').app (Opposite.op (T.obj X))
  exact ⟨g.symm ≪≫ R.mapIso f.symm ≪≫ R.mapIso (T.mapIso e)⟩

end BGG.TranslationRootCosetSingleWall

