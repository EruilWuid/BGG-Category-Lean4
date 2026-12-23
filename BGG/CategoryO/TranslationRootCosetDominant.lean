import BGG.CategoryO.TranslationRootCosetProjective
import BGG.CategoryO.TranslationRootCosetFlag

/-! Reverse translation of a dominant target Verma yields one actual projective cover. -/

noncomputable section

namespace BGG.TranslationRootCosetDominant

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetUpperClosure TranslationRootCosetProjective
open TranslationVermaFiltration
open Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

/-- At arbitrary weights, shifted dominance is maximality for root-order comparison
inside the ambient dot orbit. Comparable weights are in the same root-coset fiber. -/
theorem dot_maximal_of_shiftedDominant (μ : H →ₗ[K] K) (hμ : Verma.ShiftedDominant H Δ μ) (w : W)
    (h : WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i)
      μ (Center.dotAction H Δ w.val μ)) : Center.dotAction H Δ w.val μ = μ := by
  let ν := Center.dotAction H Δ w.val μ
  have hχ : Center.centralCharacter H Δ ν = Center.centralCharacter H Δ μ :=
    AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w μ)
  have hq : rootCosetOf H ν = rootCosetOf H μ := Verma.coset_eq_of_weightLE H Δ h
  obtain ⟨g,hg,he⟩ := (Verma.central_and_coset_eq_iff_stabilizer_dot H Δ ν μ).mp ⟨hχ,hq⟩
  obtain ⟨f,hf⟩ := Verma.embeds_dominant_rootCosetStabilizer_orbit H Δ μ hμ g hg
  have hf0 : f ≠ 0 := by
    intro heq
    apply Verma.generator_ne_zero H Δ (Center.dotAction H Δ g μ)
    apply hf
    rw [heq,LinearMap.zero_apply,LinearMap.zero_apply]
  have hle := Verma.highestWeight_le_of_hom_ne_zero H Δ f hf0
  rw [he] at hle
  exact weightLE_antisymm Δ.linearIndepOn_root hle h

/-- The canonical quotient of a shifted dominant Verma is its actual projective cover. -/
theorem blockVerma_iso_projective
    (χ : Subalgebra.center K U →ₐ[K] K) (μ : H →ₗ[K] K)
    (hχ : Center.centralCharacter H Δ μ = χ) (hμ : Verma.ShiftedDominant H Δ μ) :
    Nonempty (blockVerma H Δ χ μ hχ ≅ centralProjective H Δ χ μ hχ) := by
  let B := Verma.maximalSubmodule H Δ μ
  let C : FiniteLengthProjectiveCover.Cover H Δ (NativeVermaExtensions.simpleObj H Δ μ) :=
    { P := vermaObject H Δ μ
      projective := verma_projective_in_categoryO H Δ μ (dot_maximal_of_shiftedDominant H Δ μ hμ)
      q := ObjectProperty.homMk (ModuleCat.ofHom B.mkQ)
      surjective := B.mkQ_surjective
      essential := by
        intro X hX
        by_contra hn
        obtain ⟨x,hx⟩ := hX (Verma.simpleGenerator H Δ μ)
        have hle := Verma.proper_le_maximalSubmodule H Δ μ X hn
        have hz := (Submodule.Quotient.mk_eq_zero B).mpr (hle x.property)
        exact Verma.simpleGenerator_ne_zero H Δ μ (hx.symm.trans hz) }
  obtain ⟨e,_⟩ := C.unique H Δ (ProjectiveClassification.simpleCover H Δ μ)
  exact ⟨(centralCategoryToO H Δ χ).preimageIso e⟩

/-- Reverse translation of a shifted dominant target Verma is the projective cover of the
unique surviving source label in that fiber and has its actual multiplicity-one Verma flag. -/
theorem reverse_dominant_verma (B : (rationalPairing H).Base) (lam mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (system H (lam+ρ)).Base)
    (hf : InFace H Δ lam mu C) (g : rootCosetStabilizer H (lam+ρ))
    (hg : Verma.ShiftedDominant H Δ (Center.dotAction H Δ g.val mu)) :
    ∃ v : rootCosetStabilizer H (lam+ρ),
      Center.dotAction H Δ v.val mu = Center.dotAction H Δ g.val mu ∧ upperWalls H Δ lam mu v ∧
      let ν := Center.dotAction H Δ g.val mu
      let A := blockVerma H Δ (Center.centralCharacter H Δ mu) ν
        (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam g) mu))
      let T' := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
      let P := centralProjective H Δ (Center.centralCharacter H Δ lam) (Center.dotAction H Δ v.val lam)
        (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam v) lam))
      Nonempty (T'.obj A ≅ P) ∧
      ∃ F : VermaFiltration (M := (T'.obj A).obj) H Δ,
        (∀ u : W, F.multiplicity (Center.dotAction H Δ u.val lam) =
          if ν = Center.dotAction H Δ u.val mu then 1 else 0) ∧
        ∀ η, F.multiplicity η ≠ 0 → ∃ u : W, Center.dotAction H Δ u.val lam = η := by
  obtain ⟨η,⟨v,_,hv,hvu⟩,_⟩ := existsUnique_surviving_weight H Δ lam mu h C hf g
  refine ⟨v,hv,hvu,?_,?_⟩
  · let ψ := Center.centralCharacter H Δ mu
    let ν := Center.dotAction H Δ g.val mu
    let q : Center.centralCharacter H Δ ν = ψ :=
      AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam g) mu)
    let T' := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
    obtain ⟨e⟩ := blockVerma_iso_projective H Δ ψ ν q hg
    obtain ⟨d⟩ := projective_iso H Δ lam mu B h C hf v hvu
    have hQ : centralProjective H Δ ψ ν q =
        centralProjective H Δ ψ (Center.dotAction H Δ v.val mu)
        (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam v) mu)) := by
      congr
      exact hv.symm
    exact ⟨T'.mapIso e ≪≫ T'.mapIso (eqToIso hQ) ≪≫ d⟩
  · exact TranslationRootCosetFlag.reverse_flag H Δ B lam mu h
      (TranslationAdjunction.reverseCompatible H Δ lam mu h) C hf (label H Δ lam g)

end BGG.TranslationRootCosetDominant

