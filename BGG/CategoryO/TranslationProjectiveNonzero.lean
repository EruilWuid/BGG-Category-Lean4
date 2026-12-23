import BGG.CategoryO.TranslationSurvivingMultiplicity
import BGG.CategoryO.ProjectiveCoverFlags

/-! Exercise §7.9. While some simple modules die on the wall, all projective
covers retain a nonzero Verma quotient under translation into a face. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationExercises
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetUpperClosure TranslationRootCosetProjective
open TranslationReverseVerma TranslationVermaFiltration TranslationCharacters
open TranslationWallRoundTrip Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "Wt" => H →ₗ[K] K
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "χ" => Center.centralCharacter H Δ
local notation "B₀" => RationalRootBaseTransport.base (rootSystem H) Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "dot" => Center.dotAction H Δ
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false


def orbitProjective (lam : Wt) (w : W) :=
  centralProjective H Δ (χ lam) (dot w.val lam)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))

def orbitVerma (lam : Wt) (w : W) :=
  blockVerma H Δ (χ lam) (dot w.val lam)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))

theorem onto_orbitVerma (lam : Wt) (w : W) :
    ∃ p : orbitProjective H Δ lam w ⟶ orbitVerma H Δ lam w, Epi p := by
  obtain ⟨f,hf,_⟩ := ProjectiveClassification.P_surjects_verma H Δ (dot w.val lam)
  let p : orbitProjective H Δ lam w ⟶ orbitVerma H Δ lam w := ObjectProperty.homMk f.hom
  exact ⟨p,(centralCategory_epi_iff_surjective H Δ (χ lam) p).mpr hf⟩

omit [IsAlgClosed K] in
theorem orbitVerma_nonzero (lam : Wt) (w : W) : ¬ IsZero (orbitVerma H Δ lam w) := by
  intro hz
  have he := congrArg (fun f => f.hom.hom) ((IsZero.iff_id_eq_zero _).mp hz)
  exact Verma.generator_ne_zero H Δ (dot w.val lam)
    (DFunLike.congr_fun he (Verma.generator H Δ (dot w.val lam)))

variable (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
local notation "T" => translation H Δ lam mu h

theorem projective_verma_quotient (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C)
    (w : W) :
    ∃ p : (T).obj (orbitProjective H Δ lam w) ⟶ orbitVerma H Δ mu w, Epi p := by
  let hr := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let : (T).IsLeftAdjoint := (TranslationAdjunction.adjunction H Δ lam mu h hr).isLeftAdjoint
  obtain ⟨p,hp⟩ := onto_orbitVerma H Δ lam w
  obtain ⟨e⟩ := TranslationRootCosetVerma.translated_verma H Δ (B₀) lam mu h C hf w
  let d : (T).obj (orbitVerma H Δ lam w) ≅ orbitVerma H Δ mu w := e
  exact ⟨(T).map p ≫ d.hom,inferInstance⟩

theorem projective_nonzero (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C)
    (w : W) : ¬ IsZero ((T).obj (orbitProjective H Δ lam w)) := by
  obtain ⟨p,hp⟩ := projective_verma_quotient H Δ lam mu h C hf w
  exact fun hz => orbitVerma_nonzero H Δ mu w (IsZero.of_epi p hz)

end BGG.TranslationExercises
