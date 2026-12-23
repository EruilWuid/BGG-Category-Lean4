import BGG.CategoryO.TranslationVermaDetection
import BGG.Weight.DominantDotBruhat
import BGG.Weight.IntegralCharacterLattice
import BGG.Weight.IntegralSimpleSigns
import BGG.CategoryO.TranslationRootCosetLongest

/-! The finite simple tensor factors used for comparing translations.
Dominant integral parameters lie in a common open shifted chamber. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationComposition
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
attribute [local instance] TranslationHomological.translation_left TranslationHomological.translation_right
local notation "C" => fun t => CentralCategory H Δ (Center.centralCharacter H Δ t)
local notation "incl" => fun t => centralCategoryToO H Δ (Center.centralCharacter H Δ t)
local notation "ch" => objCharacter H Δ
local notation "V" => TranslationVermaFiltration.orbitVerma H Δ
local notation "S" => TranslationIntegralEquivalence.orbitSimple H Δ
local notation "T" => TranslationFunctors.translation H Δ
local notation "compat" => Center.IntegralWeight H Δ
local notation "rev" => TranslationAdjunction.reverseCompatible H Δ
local notation "q" => rootCosetOf H

local notation "Φ" => rootSystem H
local notation "cr" => RootPairing.coroot (rootSystem H)
local notation "dom" => DominantIntegral H Δ
local notation "rep" => TranslationFunctors.representative H Δ
local notation "B" => Weight.RationalIntegralSubsystem.base H Δ
local notation "G" => generatorBasis H Δ


omit [IsAlgClosed K] in
theorem positive_shifted (a : Wt) (ha : dom a) (i : H.root) (hi : Δ.IsPos i) :
    ∃ n : ℕ, 0 < n ∧ (a+ρ) (cr i) = (n:K) := by
  obtain ⟨n,hn,hne⟩ := RegularAntidominantIntegral.positive_coroot H Δ
    (oppositeDotWeight_regularAntidominantIntegral H Δ ha) i hi
  rw [oppositeDotWeight_shift,LinearMap.neg_apply,neg_inj] at hne
  exact ⟨n,hn,hne⟩

omit [IsAlgClosed K] in
theorem dominant_face (a b : Wt) (ha : dom a) (hb : dom b) :
    InFace H Δ a b (B (a+ρ)) := by
  have hp (i : (B (a+ρ)).support) : Δ.IsPos i.val.val := by
    apply (integralAmbientBase_isPos_iff H Δ (a+ρ) i.val).mp
    apply (RationalRootBaseTransport.isPos_iff (integralRootPairing H (a+ρ))
      (integralAmbientBase H Δ (a+ρ)) i.val).mp
    exact (B (a+ρ)).isPos_of_mem_support i.property
  constructor
  · intro i
    obtain ⟨n,_,he⟩ := positive_shifted H Δ a ha _ (hp i)
    exact ⟨n,he⟩
  constructor
  · intro i
    obtain ⟨n,_,he⟩ := positive_shifted H Δ b hb _ (hp i)
    exact ⟨n,he⟩
  · intro i hi
    obtain ⟨n,hn,he⟩ := positive_shifted H Δ a ha _ (hp i)
    exact (Nat.cast_ne_zero.mpr hn.ne' (he.symm.trans hi)).elim

theorem translated_dominant (a b : Wt) (ha : dom a) (hb : dom b)
    (h : compat (b-a)) :
    Nonempty ((T a b h).obj (centralSimple H Δ (χ a) a rfl) ≅
      centralSimple H Δ (χ b) b rfl) := by
  obtain ⟨e⟩ := TranslationRootCosetEquivalence.simple_iso H Δ (B₀) a b h
    (rev a b h) (B (a+ρ)) (B (b+ρ)) (dominant_face H Δ a b ha hb)
    (dominant_face H Δ b a hb ha) 1
  have hx (x : Wt) : S x 1 = centralSimple H Δ (χ x) x rfl := by
    unfold orbitSimple
    congr 1
    exact Center.dotAction_one H Δ x
  rw [hx,hx] at e
  exact ⟨e⟩

theorem representative_at (x y : Wt) (h : compat (y-x)) (w : W)
    (hd : dom (w • (y-x))) : rep x y h = w • (y-x) := by
  let a := (Center.exists_dominantIntegral_in_weyl_orbit H Δ h).choose
  let b : Center.simpleReflectionGroup H Δ :=
    ⟨w.val,by rw [Center.simpleReflectionGroup_eq_weylGroup];exact w.property⟩
  exact TranslationAdjunction.dominant_orbit_eq H Δ (y-x) a b (representative_dominant H Δ x y h) hd

theorem representative_conjugate (x y a b : Wt)
    (h : compat (y-x)) (h' : compat (b-a)) (w : W) (he : b-a = w • (y-x)) :
    rep a b h' = rep x y h := by
  let v := (Center.exists_dominantIntegral_in_weyl_orbit H Δ h').choose
  let u : W := ⟨v.val,Center.simpleReflectionGroup_le_weylGroup H Δ v.property⟩
  have hu : rep a b h' = (u*w) • (y-x) := by
    rw [mul_smul,← he]
    rfl
  have hd := representative_dominant H Δ a b h'
  rw [hu] at hd
  exact hu.trans (representative_at H Δ x y h _ hd).symm

end BGG.TranslationComposition
