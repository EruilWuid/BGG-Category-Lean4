import BGG.CategoryO.TranslationIntegralEquivalence
import BGG.CategoryO.StandardFiltrationHomMultiplicity

/-! Translation out of the closure of an integral facet gives the fiber Verma flag. -/
noncomputable section
namespace BGG.TranslationReverseVerma
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CategoryO
open TranslationFunctors TranslationVermaFiltration
open Weight.RationalWeylDistance Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
universe u

section Hom
variable {K C D : Type*} [Field K] [Category C] [Category D] [Preadditive C] [Preadditive D]
  [Linear K C] [Linear K D] {F : C ⥤ D} {G : D ⥤ C} [G.Additive] [Functor.Linear K G]

def linearAdjointHom (a : F ⊣ G) (X : C) (Y : D) :
    (F.obj X ⟶ Y) ≃ₗ[K] (X ⟶ G.obj Y) where
  toEquiv := a.homEquiv X Y
  map_add' f g := by
    change a.homEquiv X Y (f+g) = a.homEquiv X Y f + a.homEquiv X Y g
    simp only [Adjunction.homEquiv_unit, Functor.map_add, Preadditive.comp_add]
  map_smul' r f := by
    change a.homEquiv X Y (r • f) = r • a.homEquiv X Y f
    simp only [Adjunction.homEquiv_unit, Functor.map_smul, Linear.comp_smul]
end Hom

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
set_option maxHeartbeats 3000000

def inclusionHom
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (X Y : CentralCategory H Δ χ) :
    (X ⟶ Y) ≃ₗ[K] ((centralCategoryToO H Δ χ).obj X ⟶ (centralCategoryToO H Δ χ).obj Y) := by
  let J := centralCategoryToO H Δ χ
  letI : J.Additive := { map_add := rfl }
  exact LinearEquiv.ofBijective (J.mapLinearMap K)
    ((Functor.FullyFaithful.ofFullyFaithful J).map_bijective X Y)

/-- Given the matching forward Verma isomorphisms, reverse translation has the
actual Verma flag counted by the dot-weight fibers. -/
theorem exists_fiber_flag_of_forward_verma (lam mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam)) (h' : Center.IntegralWeight H Δ (lam-mu))
    (hforward : ∀ v : (rootSystem H).weylGroup,
      Nonempty ((translation H Δ lam mu h).obj
        (blockVerma H Δ (Center.centralCharacter H Δ lam) (Center.dotAction H Δ v.val lam)
          (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ v lam))) ≅
        blockVerma H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ v.val mu)
          (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ v mu))))
    (w : (rootSystem H).weylGroup) :
    let W := blockVerma H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ w.val mu)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
    let N := (translation H Δ mu lam h').obj W
    ∃ F : VermaFiltration (M := N.obj) H Δ,
      (∀ v : (rootSystem H).weylGroup, F.multiplicity (Center.dotAction H Δ v.val lam) =
        if Center.dotAction H Δ w.val mu = Center.dotAction H Δ v.val mu then 1 else 0) ∧
      ∀ η, F.multiplicity η ≠ 0 → ∃ v : (rootSystem H).weylGroup, Center.dotAction H Δ v.val lam = η := by
  classical
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let ν := Center.dotAction H Δ w.val mu
  let hw : Center.centralCharacter H Δ ν = ψ := AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu)
  let W := blockVerma H Δ ψ ν hw
  let T := translation H Δ lam mu h
  let T' := translation H Δ mu lam h'
  let N := T'.obj W
  let a : T' ⊣ T := TranslationAdjunction.adjunction H Δ mu lam h' h
  let τ := Chevalley.rootAntiInvolution H Δ
  let hτ := Chevalley.rootAntiInvolution_cartan H Δ
  let Dχ := CentralDuality.blockFunctor H Δ τ hτ χ
  let Dψ := CentralDuality.blockFunctor H Δ τ hτ ψ
  let J := centralCategoryToO H Δ χ
  let j := TranslationDuality.translationDualIso H Δ τ hτ lam mu h
  let b := representative H Δ mu lam h'
  letI := Verma.simpleQuotient_finite_of_dominantIntegral H Δ b (representative_dominant H Δ mu lam h')
  obtain ⟨F,hF⟩ := exists_flag H Δ (Verma.SimpleQuotient H Δ b) ψ χ ν hw
  refine ⟨F,?_,?_⟩
  · intro v
    let η := Center.dotAction H Δ v.val lam
    let ξ := Center.dotAction H Δ v.val mu
    let V := blockVerma H Δ χ η (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ v lam))
    let W' := blockVerma H Δ ψ ξ (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ v mu))
    obtain ⟨e⟩ := hforward v
    let e' : T.obj V ≅ W' := e
    let D := Dχ.obj (Opposite.op V)
    let D' := Dψ.obj (Opposite.op W')
    let u : T.obj D ≅ D' := j.app (Opposite.op V) ≪≫ Dψ.mapIso e'.symm.op
    let eHom := (inclusionHom H Δ χ N D).symm.trans
      ((linearAdjointHom (K := K) a W D).trans
        ((Linear.homCongr K (Iso.refl W) u).trans (inclusionHom H Δ ψ W D')))
    have hdim :
        finrank K (J.obj N ⟶ HighestWeightDuality.dualVermaObj H Δ τ hτ η) =
          finrank K (NativeVermaExtensions.vermaObj H Δ ν ⟶ HighestWeightDuality.dualVermaObj H Δ τ hτ ξ) :=
      eHom.finrank_eq
    exact (StandardFiltration.finrank_hom_dualVerma_eq_multiplicity H Δ τ hτ (J.obj N) F η).symm.trans
      (hdim.trans (StandardFiltration.native_verma_dualVerma_finrank H Δ τ hτ ν ξ))
  · intro η hn
    have hc : (χ : _ → K) = (Center.centralCharacter H Δ η : _ → K) := by
      by_contra hc
      exact hn ((hF η).trans (if_neg hc))
    exact (Center.centralCharacter_eq_iff_weylDotOrbit H Δ η lam).mp
      (AlgHom.ext fun z => (congrFun hc z).symm)

/-- A reverse translation has a genuine Verma flag with one factor at every
source label in the target dot-weight fiber, and no other factors. -/
theorem exists_fiber_flag
    (B : (rationalPairing H).Base) (lam mu : H →ₗ[K] K)
    (hl : Center.IntegralWeight H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (hf : InFaceClosure (rationalPairing H) B (TranslationIntegralFacet.shifted H Δ lam hl)
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (w : (rootSystem H).weylGroup) :
    let W := blockVerma H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ w.val mu)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
    let N := (translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)).obj W
    ∃ F : VermaFiltration (M := N.obj) H Δ,
      (∀ v : (rootSystem H).weylGroup, F.multiplicity (Center.dotAction H Δ v.val lam) =
        if Center.dotAction H Δ w.val mu = Center.dotAction H Δ v.val mu then 1 else 0) ∧
      ∀ η, F.multiplicity η ≠ 0 → ∃ v : (rootSystem H).weylGroup, Center.dotAction H Δ v.val lam = η :=
  exists_fiber_flag_of_forward_verma H Δ lam mu (Center.integralWeight_sub H Δ hm hl)
    (Center.integralWeight_sub H Δ hl hm)
    (TranslationIntegralFacet.translated_verma H Δ B lam mu hl hm hf) w

end BGG.TranslationReverseVerma
