import BGG.CategoryO.TranslationBottomPair
import BGG.CategoryO.TranslationRootCosetHeadSocle
import BGG.CategoryO.LoewyThreeLayers

/-! The final example of §7.14. The bottom label is the identity in the
antidominant convention. The translated simple has Loewy length three. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationRootCosetSingleWall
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

open TranslationExercises
variable (lam mu : H →ₗ[K] K)
local notation "G" => rootCosetStabilizer H (lam+Center.rho H Δ)
local notation "P" => system H (lam+Center.rho H Δ)
local notation "M" => Verma.Space H Δ
local notation "A" => Verma.isInCategoryO H Δ
local notation "m" => characterMultiplicity H Δ
local notation "J" => Verma.maximalSubmodule H Δ
variable (h : Center.IntegralWeight H Δ (mu-lam))
  (C : (system H (lam+Center.rho H Δ)).Base) (hf : InFace H Δ lam mu C)
  (i : C.support)
  (hi : (mu+Center.rho H Δ) ((rootSystem H).coroot i.val.val) = 0)
  (hu : ∀ j : C.support, (mu+Center.rho H Δ) ((rootSystem H).coroot j.val.val)=0 → j=i)
  (hr : (lam+Center.rho H Δ) ((rootSystem H).coroot i.val.val) ≠ 0)
  (ha : ShiftedAntidominant H Δ lam) (hb : ShiftedAntidominant H Δ mu)
local notation "s" => reflection H Δ lam C i
local notation "ζ" => Center.dotAction H Δ (Subtype.val (reflection H Δ lam C i)) lam

open LoewyRadicalSeries TranslationRootCosetReverseSimple TranslationRootCosetProjective
local notation "w" => TranslationRootCosetUpperClosure.label H Δ lam 1
local notation "R" => translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
local notation "Z" => Functor.obj (R) (orbitSimple H Δ mu (w))


include hf hi hu hr ha hb in
theorem bottom_extension :
    ∃ a : M (ζ) →ₗ[U] (Z).obj, ∃ p : (Z).obj →ₗ[U] M lam,
      Function.Injective a ∧ Function.Surjective p ∧ Function.Exact a p := by
  have hg := unit_upperWalls H Δ lam mu ha
  let η := dot (1 : G).val mu
  have hη : η = mu := Center.dotAction_one H Δ mu
  have hs : IsSimpleModule U (M η) := by
    rw [hη]
    exact (Verma.simple_iff_no_positive_wall H Δ mu).mpr hb
  have hd := (Verma.maximalSubmodule_eq_bot_iff_simple H Δ η).mpr hs
  let V := blockVerma H Δ (χ mu) η (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (w) mu))
  let e : V ≅ orbitSimple H Δ mu (w) :=
    ObjectProperty.isoMk _ (Submodule.quotEquivOfEqBot _ hd).symm.toModuleIso
  let A₀ := (R).obj V
  let d : A₀.obj ≃ₗ[U] (Z).obj :=
    ((centralCategoryToO H Δ (χ lam) ⋙ categoryOInclusion K L H (nPos H Δ)).mapIso ((R).mapIso e)).toLinearEquiv
  have he : ∃ a : M (ζ) →ₗ[U] A₀.obj, ∃ p : A₀.obj →ₗ[U] M lam,
      Function.Injective a ∧ Function.Surjective p ∧ Function.Exact a p := by
    have hm := reverse_verma_sequence H Δ lam mu (B₀) h C hf i hi hu hr 1 hg
    dsimp only at hm
    rw [one_mul,show dot (1 : G).val lam = lam from Center.dotAction_one H Δ lam] at hm
    obtain ⟨a,p,hai,hp,hex,_⟩ := hm
    exact ⟨a,p,hai,hp,hex⟩
  obtain ⟨a,p,hai,hp,hex⟩ := he
  refine ⟨d.toLinearMap.comp a,p.comp d.symm.toLinearMap,d.injective.comp hai,
    hp.comp d.symm.surjective,fun x => ?_⟩
  change p (d.symm x) = 0 ↔ ∃ u, d (a u) = x
  rw [hex (d.symm x)]
  exact exists_congr fun _ => d.eq_symm_apply

include hf hi hu hr ha hb in
theorem bottom_three_layers :
    let N := (Z).obj
    ∃ a : M (ζ) →ₗ[U] N, Function.Injective a ∧
      series U N 1 = a.range ∧ series U N 2 = (J (ζ)).map a ∧
      IsAtom (series U N 2) ∧ series U N 3 = ⊥ := by
  let N := (Z).obj
  obtain ⟨a,p,hainj,hp,he⟩ := bottom_extension H Δ lam mu h C hf i hi hu hr ha hb
  obtain ⟨hd,_⟩ := bottom_neighbor_radical H Δ lam mu h C hf i hi hu hr ha hb
  obtain ⟨⟨e⟩,_⟩ := head_and_socle H Δ (B₀) lam mu h C hf 1 (unit_upperWalls H Δ lam mu ha)
  let : IsSimpleModule U (orbitSimple H Δ lam (w)).obj :=
    Verma.simpleQuotient_isSimple H Δ (dot (1:G).val lam)
  have hh : IsSimpleModule U (N ⧸ Module.jacobson U N) := IsSimpleModule.congr e
  let := (Verma.simple_iff_no_positive_wall H Δ lam).mpr ha
  obtain ⟨hno,har⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp ((Z).property.1.isFiniteLength H Δ)
  let : IsNoetherian U N := hno
  let : IsArtinian U N := har
  let : IsArtinian U (M (ζ)) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp ((A (ζ)).isFiniteLength H Δ)).2
  exact ⟨a,hainj,series_three a p hainj hp he hh (J (ζ)) (Verma.maximalSubmodule_isCoatom H Δ (ζ))
    hd (Verma.proper_le_maximalSubmodule H Δ (ζ))⟩

end BGG.TranslationRootCosetSingleWall
