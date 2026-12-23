import BGG.CategoryO.TranslationLinkage
import BGG.CategoryO.TranslationRootCosetAntidominantMultiplicity
import BGG.Verma.MultiplicityFreeMaximal
import BGG.Verma.VermaSubmoduleFiniteness
import BGG.Verma.SimplicityCriterion
import BGG.Weight.IntegralSimpleSigns

/-! At the bottom of an antidominant single-wall pair the neighboring
Verma has exactly two factors. This uses the actual integral Weyl group
and does not require the weights themselves to be integral. -/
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


include h hf hi hu hb in
theorem below_bottom_pair {ν : Wt} (hν : Verma.StrongLinkage H Δ ν (ζ)) :
    ν = lam ∨ ν = ζ := by
  obtain ⟨u,hu',hs⟩ := specialize_strong H Δ lam mu h C hf hν (s) rfl
  have hp : dot (s).val mu = mu := by
    simpa only [one_mul,Subgroup.coe_one,Center.dotAction_one] using
      paired_target H Δ lam mu C i hi 1
  rw [hp] at hs
  have hle : dot u.val mu = mu := by
    obtain he|⟨_,_,a,hp',n,hn,hc,_⟩ := Relation.ReflTransGen.cases_tail hs
    · exact he.symm
    · exact (hb a hp' n hn hc).elim
  have he := (fiber_iff H Δ lam mu h C hf i hi hu 1 u).mp
    (hle.trans (Center.dotAction_one H Δ mu).symm)
  rw [hu']
  rcases he with e|e
  · left;rw [e,Subgroup.coe_one,Center.dotAction_one]
  · right;rw [e,one_mul]

include h hf hi hu hr ha in
theorem bottom_occurs_once : m (A (ζ)) lam = 1 := by
  have he := neighbor_multiplicity_eq H Δ lam mu (B₀) h C hf i hi hu hr 1
    (unit_upperWalls H Δ lam mu ha) 1
  let r := fun x y : Wt => m (A x) y
  change r (dot (1:G).val lam) (dot (1:G).val lam) =
    r (dot ((1:G)*(s)).val lam) (dot (1:G).val lam) at he
  rw [one_mul,Subgroup.coe_one,Center.dotAction_one] at he
  exact he.symm.trans (Verma.characterMultiplicity_highest H Δ lam)

include hr in
theorem adjacent_ne_bottom : ζ ≠ lam := by
  simpa only [one_mul,Subgroup.coe_one,Center.dotAction_one] using paired_source_ne H Δ lam C i hr 1

include h hf hi hu hr ha hb in
theorem bottom_neighbor_radical :
    IsAtom (J (ζ)) ∧ Nonempty ((J (ζ)) ≃ₗ[U] M lam) := by
  have hl := bottom_occurs_once H Δ lam mu h C hf i hi hu hr ha
  have ht := adjacent_ne_bottom H Δ lam C i hr
  have hlink := (Verma.characterMultiplicity_pos_iff_strongLinkage H Δ (ζ) lam).mp
    (by rw [hl];norm_num)
  obtain ⟨g,hg⟩ := Verma.strongLinkage_embeds H Δ hlink
  have hg' : g ≠ 0 := by
    intro hz
    apply Verma.generator_ne_zero H Δ lam
    apply hg
    rw [hz];rfl
  have hm (ν : Wt) : m (A (ζ)) ν ≤ 1 := by
    by_contra! hh
    obtain rfl|rfl := below_bottom_pair H Δ lam mu h C hf i hi hu hb
      (Verma.strongLinkage_of_characterMultiplicity_pos H Δ _ _ (lt_trans (by norm_num) hh))
    · exact hh.ne hl.symm
    · rw [Verma.characterMultiplicity_highest] at hh
      exact lt_irrefl _ hh
  have he : J (ζ) = g.range := by
    refine le_antisymm ?_ (Verma.hom_range_le_maximal_of_ne H Δ g hg ht.symm)
    rw [← Verma.properVermaSum_eq_maximal H Δ (ζ) hm]
    refine iSup_le fun ν => iSup_le fun hn => iSup_le fun f => iSup_le fun hfinj => ?_
    have hν := ((Verma.embeds_iff_strongLinkage H Δ _ _).mp ⟨f,hfinj⟩)
    have heq := (below_bottom_pair H Δ lam mu h C hf i hi hu hb hν).resolve_right hn
    subst ν
    have hfn : f ≠ 0 := by
      intro hz
      apply Verma.generator_ne_zero H Δ lam
      apply hfinj
      rw [hz];rfl
    exact (Verma.range_eq_of_verma_homs H Δ (ζ) lam f g hfn hg').le
  rw [he]
  let e := LinearEquiv.ofInjective g hg
  let := (Verma.simple_iff_no_positive_wall H Δ lam).mpr ha
  exact ⟨isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr e.symm),⟨e.symm⟩⟩

end BGG.TranslationRootCosetSingleWall
