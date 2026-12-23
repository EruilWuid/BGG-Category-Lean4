import BGG.CategoryO.TranslationRootCosetProjective
import BGG.CategoryO.TranslationWallRoundTrip
import BGG.CategoryO.CentralProjectionHom

/-! §7.7 exercise, including input objects not confined to a single block. -/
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


theorem projection_multiplicity (ψ : Subalgebra.center K U →ₐ[K] K) (η : Wt)
    (hη : χ η = ψ) (M : O) :
    characterMultiplicity H Δ M.property η =
      characterMultiplicity H Δ ((projection H Δ ψ).obj M).property.1 η := by
  let p := centralProjective H Δ ψ η hη
  have he := (CentralProjectionHom.fromPure H Δ ψ p M).finrank_eq
  rw [← ProjectiveMultiplicity.finrank_P_hom_eq_characterMultiplicity H Δ η M,
    ← projective_hom_multiplicity H Δ ψ η hη]
  exact congrArg (fun n : ℕ => (n:ℤ)) he

variable (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
local notation "T" => translation H Δ lam mu h
local notation "G" => rootCosetStabilizer H (lam+ρ)
local notation "P" => system H (lam+ρ)

theorem block_multiplicity (C : (P).Base) (hf : InFace H Δ lam mu C)
    (g : G) (hg : upperWalls H Δ lam mu g) (M : CentralCategory H Δ (χ lam)) :
    characterMultiplicity H Δ M.property.1 (dot g.val lam) =
      characterMultiplicity H Δ ((T).obj M).property.1 (dot g.val mu) := by
  let hr := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let R := translation H Δ mu lam hr
  let η := dot g.val lam
  let ν := dot g.val mu
  have hη : χ η = χ lam :=
    AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam g) lam)
  have hν : χ ν = χ mu :=
    AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam g) mu)
  let p := centralProjective H Δ (χ mu) ν hν
  let q := centralProjective H Δ (χ lam) η hη
  obtain ⟨e⟩ := TranslationRootCosetProjective.projective_iso H Δ lam mu (B₀) h C hf g hg
  let d : R.obj p ≅ q := e
  let a : R ⊣ (T) := TranslationAdjunction.adjunction H Δ mu lam hr h
  have hd := (Linear.homCongr K d.symm (Iso.refl M)).finrank_eq.trans
    (linearAdjointHom (K:=K) a p M).finrank_eq
  exact (projective_hom_multiplicity H Δ (χ lam) η hη M).symm.trans
    ((congrArg (fun n : ℕ => (n:ℤ)) hd).trans
      (projective_hom_multiplicity H Δ (χ mu) ν hν ((T).obj M)))

theorem surviving_multiplicity (C : (P).Base) (hf : InFace H Δ lam mu C) (g : G)
    (hs : ¬ IsZero ((T).obj (orbitSimple H Δ lam (label H Δ lam g)))) (M : O) :
    characterMultiplicity H Δ M.property (dot g.val lam) =
      characterMultiplicity H Δ ((T).obj ((projection H Δ (χ lam)).obj M)).property.1 (dot g.val mu) := by
  have hu := (nonzero_iff_upperWalls H Δ lam mu (B₀) h C hf g).mp hs
  exact (projection_multiplicity H Δ (χ lam) _ (AlgHom.ext
    (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam g) lam)) M).trans
    (block_multiplicity H Δ lam mu h C hf g hu _)

end BGG.TranslationExercises
