import BGG.CategoryO.TranslationRootCosetWallVerma
import BGG.CategoryO.TranslationSimpleWallCrossing

/-! The actual simple head and socle data for arbitrary compatible reverse translations. -/

noncomputable section

namespace BGG.TranslationRootCosetReverseSimple

open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetUpperClosure TranslationRootCosetProjective
open TranslationReverseVerma TranslationReverseProjective Verma.FiniteSimpleRationalNorm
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
local notation "W" => RootPairing.weylGroup (rootSystem H)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

/-- The actual simple labels admitting a map to or from the reversed simple consist
of the unique surviving source weight, where both Hom spaces are one-dimensional. -/
theorem finrank_homs (B : (rationalPairing H).Base)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base) (hf : InFace H Δ lam mu C)
    (g : G) (hg : upperWalls H Δ lam mu g) (t : W) :
    let Z := (translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)).obj
      (orbitSimple H Δ mu (label H Δ lam g))
    let S := orbitSimple H Δ lam t
    let c := if Center.dotAction H Δ g.val lam = Center.dotAction H Δ t.val lam then 1 else 0
    finrank K (Z ⟶ S) = c ∧ finrank K (S ⟶ Z) = c := by
  let w := label H Δ lam g
  let η := Center.dotAction H Δ g.val lam
  let ν := Center.dotAction H Δ g.val mu
  let ξ := Center.dotAction H Δ t.val lam
  let ε := Center.dotAction H Δ t.val mu
  let T := translation H Δ lam mu h
  let h' := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let T' := translation H Δ mu lam h'
  let X := orbitSimple H Δ mu w
  let S := orbitSimple H Δ lam t
  let a : T' ⊣ T := TranslationAdjunction.adjunction H Δ mu lam h' h
  let b : T ⊣ T' := TranslationAdjunction.adjunction H Δ lam mu h h'
  change finrank K (T'.obj X ⟶ S) = (if η=ξ then 1 else 0) ∧
    finrank K (S ⟶ T'.obj X) = (if η=ξ then 1 else 0)
  rw [(linearAdjointHom (K := K) a X S).finrank_eq,← (linearAdjointHom (K := K) b S X).finrank_eq]
  by_cases ht : IsZero (T.obj S)
  · have hne : η ≠ ξ := by
      intro he
      have hs := orbitSimple_eq_of_weight H Δ lam w t he
      have hz : IsZero (T.obj (orbitSimple H Δ lam w)) := by rw [hs]; exact ht
      exact (nonzero_iff_upperWalls H Δ lam mu B h C hf g).mpr hg hz
    letI : Subsingleton (X ⟶ T.obj S) := ⟨fun f f' => ht.eq_of_tgt f f'⟩
    letI : Subsingleton (T.obj S ⟶ X) := ⟨fun f f' => ht.eq_of_src f f'⟩
    simp only [hne,ite_false,Module.finrank_zero_of_subsingleton,and_self]
  · have ht' := (TranslationRootCosetSurvival.nonzero_iff H Δ B lam mu h C hf t).mp ht
    obtain ⟨e⟩ := TranslationRootCosetSurvival.survives H Δ B lam mu h C hf t ht'
    have heq : ν=ε ↔ η=ξ := by
      constructor
      · intro he
        let j : G := ⟨t.val,mem_of_target_eq H Δ lam mu h g t he.symm⟩
        have hj := (nonzero_iff_upperWalls H Δ lam mu B h C hf j).mp ht
        exact source_eq_of_common_target H Δ lam mu h C hf g j hg hj he
      · exact TranslationRootCosetFaceSign.dot_eq_target_of_source H Δ lam mu C hf w t
    have hd₁ := (Linear.homCongr K (Iso.refl X) e).finrank_eq.trans
      (TranslationSimpleWallCrossing.finrank_hom_orbitSimples H Δ mu w t)
    have hd₂ := (Linear.homCongr K e (Iso.refl X)).finrank_eq.trans
      (TranslationSimpleWallCrossing.finrank_hom_orbitSimples H Δ mu t w)
    change finrank K (X ⟶ T.obj S) = (if ν=ε then 1 else 0) at hd₁
    change finrank K (T.obj S ⟶ X) = (if ε=ν then 1 else 0) at hd₂
    by_cases he : ν=ε
    · have hs := heq.mp he
      rw [if_pos he] at hd₁
      rw [if_pos he.symm] at hd₂
      rw [if_pos hs]
      exact ⟨hd₁,hd₂⟩
    · have hs : η≠ξ := fun h => he (heq.mpr h)
      rw [if_neg he] at hd₁
      rw [if_neg (Ne.symm he)] at hd₂
      rw [if_neg hs]
      exact ⟨hd₁,hd₂⟩

/-- The surviving simple embeds into and is a quotient of the actual reversed simple. -/
theorem exists_mono_epi (B : (rationalPairing H).Base)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base) (hf : InFace H Δ lam mu C)
    (g : G) (hg : upperWalls H Δ lam mu g) :
    let S := orbitSimple H Δ lam (label H Δ lam g)
    let Z := (translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)).obj
      (orbitSimple H Δ mu (label H Δ lam g))
    (∃ i : S ⟶ Z, Mono i) ∧ (∃ p : Z ⟶ S, Epi p) := by
  let w := label H Δ lam g
  let S := orbitSimple H Δ lam w
  let Z := (translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)).obj
    (orbitSimple H Δ mu w)
  have hd := finrank_homs H Δ lam mu B h C hf g hg w
  change finrank K (Z ⟶ S) = (if Center.dotAction H Δ g.val lam = Center.dotAction H Δ g.val lam then 1 else 0) ∧
    finrank K (S ⟶ Z) = (if Center.dotAction H Δ g.val lam = Center.dotAction H Δ g.val lam then 1 else 0) at hd
  rw [if_pos rfl] at hd
  have exists_nonzero {A : Type u} [AddCommGroup A] [Module K A]
      (ha : finrank K A = 1) : ∃ v : A, v≠0 := by
    by_contra hn
    letI : Subsingleton A := subsingleton_of_forall_eq 0 (fun v => by
      by_contra h
      exact hn ⟨v,h⟩)
    rw [Module.finrank_zero_of_subsingleton] at ha
    omega
  obtain ⟨q,hq⟩ := exists_nonzero hd.1
  obtain ⟨p,hp⟩ := exists_nonzero hd.2
  letI : IsSimpleModule U S.obj := Verma.simpleQuotient_isSimple H Δ (Center.dotAction H Δ g.val lam)
  have nonzero_hom {X Y : CentralCategory H Δ (Center.centralCharacter H Δ lam)}
      (f : X ⟶ Y) (h : f≠0) : f.hom.hom≠0 := by
    intro he
    apply h
    apply ObjectProperty.hom_ext
    exact ModuleCat.hom_ext he
  exact ⟨⟨p,(centralCategory_mono_iff_injective H Δ _ p).mpr
      (LinearMap.injective_of_ne_zero (nonzero_hom p hp))⟩,
    ⟨q,(centralCategory_epi_iff_surjective H Δ _ q).mpr
      (LinearMap.surjective_of_ne_zero (nonzero_hom q hq))⟩⟩

end BGG.TranslationRootCosetReverseSimple

