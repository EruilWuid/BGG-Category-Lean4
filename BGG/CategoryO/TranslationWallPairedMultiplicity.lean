import BGG.CategoryO.TranslationWallRoundTrip
import BGG.CategoryO.TranslationWallVermaSequence
import BGG.Verma.SubmoduleMultiplicity
import BGG.Verma.BGGNecessity

/-! The killed partner occurs once in the reverse-translated wall simple. -/
noncomputable section
namespace BGG.TranslationWallPairedMultiplicity
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO TranslationFunctors TranslationVermaFiltration TranslationIntegralEquivalence
open Weight Weight.RationalWeylDistance Weight.RationalRootBaseTransport Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => RootPairing.weylGroup (rootSystem H)
set_option maxHeartbeats 2800000

/-- A surjection factors onto another quotient when its kernel is smaller. -/
theorem factor_surjections {R M A B : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (p : M →ₗ[R] A) (q : M →ₗ[R] B) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hk : p.ker ≤ q.ker) : ∃ f : A →ₗ[R] B, Function.Surjective f := by
  let e := p.quotKerEquivOfSurjective hp
  let l := p.ker.liftQ q hk
  have hl : Function.Surjective l := by
    intro y
    obtain ⟨x,rfl⟩ := hq y
    exact ⟨p.ker.mkQ x,rfl⟩
  exact ⟨l.comp e.symm.toLinearMap, hl.comp e.symm.surjective⟩

section Multiplicity
variable {A B C : Type u}
  [AddCommGroup A] [Module K A] [Module (UniversalEnvelopingAlgebra K L) A]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) A] [SMulCommClass (UniversalEnvelopingAlgebra K L) K A]
  [AddCommGroup B] [Module K B] [Module (UniversalEnvelopingAlgebra K L) B]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) B] [SMulCommClass (UniversalEnvelopingAlgebra K L) K B]
  [AddCommGroup C] [Module K C] [Module (UniversalEnvelopingAlgebra K L) C]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) C] [SMulCommClass (UniversalEnvelopingAlgebra K L) K C]

/-- Composition multiplicity is additive across an actual exact sequence. -/
theorem multiplicity_add_of_exact
    (hA : IsInCategoryO K L H (nPos H Δ) A) (hB : IsInCategoryO K L H (nPos H Δ) B)
    (hC : IsInCategoryO K L H (nPos H Δ) C) (f : A →ₗ[U] B) (g : B →ₗ[U] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (he : Function.Exact f g) (ν : H →ₗ[K] K) :
    characterMultiplicity H Δ hB ν = characterMultiplicity H Δ hA ν + characterMultiplicity H Δ hC ν := by
  let a : characterLattice H Δ := ⟨formalCharacter H A,hA.formalCharacter_mem_characterLattice H Δ⟩
  let b : characterLattice H Δ := ⟨formalCharacter H B,hB.formalCharacter_mem_characterLattice H Δ⟩
  let c : characterLattice H Δ := ⟨formalCharacter H C,hC.formalCharacter_mem_characterLattice H Δ⟩
  have h : b = a + c := Subtype.ext (hB.formalCharacter_add_of_exact H Δ f g hf hg he)
  simpa only [map_add, Basis.coord_apply, characterMultiplicity] using congrArg ((simpleCharacterBasis H Δ).coord ν) h

/-- A surjection can only decrease the composition multiplicity of each simple label. -/
theorem multiplicity_le_of_surjective
    (hB : IsInCategoryO K L H (nPos H Δ) B) (hC : IsInCategoryO K L H (nPos H Δ) C)
    (f : B →ₗ[U] C) (hf : Function.Surjective f) (ν : H →ₗ[K] K) :
    characterMultiplicity H Δ hC ν ≤ characterMultiplicity H Δ hB ν := by
  letI : IsNoetherianRing U := enveloping_isNoetherianRing
  have he : Function.Exact f.ker.subtype f := LinearMap.exact_iff.mpr f.ker.range_subtype.symm
  have h := multiplicity_add_of_exact H Δ (hB.submodule f.ker) hB hC f.ker.subtype f
    f.ker.subtype_injective hf he ν
  have hnn := characterMultiplicity_nonneg H Δ (hB.submodule f.ker) ν
  omega
end Multiplicity

/-- Humphreys 7.14(e) for a regular integral source and a single integral wall. -/
theorem paired_multiplicity_eq_one (lam mu : H →ₗ[K] K) (hd : DominantIntegral H Δ lam)
    (hm : Center.IntegralWeight H Δ mu) (j : Δ.support)
    (hf : InFaceClosure (rationalPairing H) (base (rootSystem H) Δ)
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (hj : (rationalPairing H).coroot' j (TranslationIntegralFacet.shifted H Δ mu hm) = 0)
    (hu : ∀ i : Δ.support, (rationalPairing H).coroot' i (TranslationIntegralFacet.shifted H Δ mu hm) = 0 → i = j)
    (w : W) (hw : weylLength H Δ (w * weylSimple H Δ j) < weylLength H Δ w) :
    let hl := Center.integralWeight_of_dominantIntegral H Δ hd
    let R := translation H Δ mu lam (Center.integralWeight_sub H Δ hl hm)
    let Z := R.obj (orbitSimple H Δ mu w)
    characterMultiplicity H Δ Z.property.1 (Center.dotAction H Δ (w * weylSimple H Δ j).val lam) = 1 := by
  letI : IsNoetherianRing U := enveloping_isNoetherianRing
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let h := Center.integralWeight_sub H Δ hm hl
  let hr := Center.integralWeight_sub H Δ hl hm
  let T := translation H Δ lam mu h
  let R := translation H Δ mu lam hr
  let a : R ⊣ T := TranslationAdjunction.adjunction H Δ mu lam hr h
  letI : R.IsLeftAdjoint := a.isLeftAdjoint
  let v := w * weylSimple H Δ j
  let η := Center.dotAction H Δ w.val lam
  let ζ := Center.dotAction H Δ v.val lam
  let ν := Center.dotAction H Δ w.val mu
  let A := blockVerma H Δ ψ ν (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
  let S := orbitSimple H Δ mu w
  let Z := R.obj S
  let N := R.obj A
  let b : A ⟶ S := ObjectProperty.homMk (ModuleCat.ofHom (Verma.maximalSubmodule H Δ ν).mkQ)
  letI : Epi b := (centralCategory_epi_iff_surjective H Δ ψ b).2 (Verma.maximalSubmodule H Δ ν).mkQ_surjective
  let q : N.obj →ₗ[U] Z.obj := (R.map b).hom.hom
  have hq : Function.Surjective q := (centralCategory_epi_iff_surjective H Δ χ (R.map b)).1 inferInstance
  obtain ⟨i,p,hi,hp,hex,_⟩ := TranslationWallVermaSequence.exists_nonsplit_sequence H Δ lam mu hd hm j hf hj hu w hw
  have hN : IsInCategoryO K L H (nPos H Δ) N.obj := N.property.1
  have hZ : IsInCategoryO K L H (nPos H Δ) Z.obj := Z.property.1
  have hlo := Verma.isInCategoryO H Δ η
  have hup := Verma.isInCategoryO H Δ ζ
  have hzero : characterMultiplicity H Δ hlo ζ = 0 := by
    have hnn := characterMultiplicity_nonneg H Δ hlo ζ
    by_contra hne
    have hpos : 0 < characterMultiplicity H Δ hlo ζ := by omega
    have hab := (dominant_strongLinkage_iff_weylBruhatLE H Δ hd v w).mp
      (Verma.strongLinkage_of_characterMultiplicity_pos H Δ η ζ hpos)
    have hbwv : WeylBruhatLE H Δ w v := by simpa only using hab
    rcases weylBruhatLE_eq_or_length_lt H Δ hbwv with he | he
    · change weylLength H Δ v < weylLength H Δ w at hw
      rw [he] at hw
      omega
    · exact (lt_asymm hw he).elim
  have hupper : characterMultiplicity H Δ hZ ζ ≤ 1 := by
    have hb := multiplicity_le_of_surjective H Δ hN hZ q hq ζ
    have ha := multiplicity_add_of_exact H Δ hup hN hlo i p hi hp hex ζ
    rw [hzero, Verma.characterMultiplicity_highest] at ha
    omega
  let f := q.comp i
  have hf0 : f ≠ 0 := by
    intro hn
    have hk : p.ker ≤ q.ker := by
      rw [LinearMap.exact_iff.mp hex]
      rintro _ ⟨x,rfl⟩
      exact DFunLike.congr_fun hn x
    obtain ⟨g,hg⟩ := factor_surjections p q hp hq hk
    have hb := multiplicity_le_of_surjective H Δ hlo hZ g hg η
    have hc := TranslationWallRoundTrip.surviving_multiplicity_eq_two H Δ lam mu hd hm j hf hj hu w hw
    rw [Verma.characterMultiplicity_highest, hc] at hb
    omega
  have hn : f.ker ≠ ⊤ := fun h => hf0 (LinearMap.ker_eq_top.mp h)
  have hker : f.rangeRestrict.ker ≤ (Verma.maximalSubmodule H Δ ζ).mkQ.ker := by
    rw [LinearMap.ker_rangeRestrict, Submodule.ker_mkQ]
    exact Verma.proper_le_maximalSubmodule H Δ ζ _ hn
  have hs : Function.Surjective f.rangeRestrict := by
    rintro ⟨y,hy⟩
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,Subtype.ext hx⟩
  obtain ⟨g,hg⟩ := factor_surjections f.rangeRestrict (Verma.maximalSubmodule H Δ ζ).mkQ
    hs (Verma.maximalSubmodule H Δ ζ).mkQ_surjective hker
  have hb := multiplicity_le_of_surjective H Δ (hZ.submodule f.range)
    (Verma.simpleQuotient_isInCategoryO H Δ ζ) g hg ζ
  have hinc := characterMultiplicity_le_of_injective H Δ (hZ.submodule f.range) hZ
    f.range.subtype f.range.subtype_injective ζ
  rw [characterMultiplicity_simple, Finsupp.single_eq_same] at hb
  change characterMultiplicity H Δ hZ ζ = 1
  omega

end BGG.TranslationWallPairedMultiplicity
