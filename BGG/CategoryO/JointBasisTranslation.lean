import BGG.CategoryO.TranslationRootCosetFaceStabilizer
import BGG.CategoryO.JointGrothendieckBases
import BGG.CategoryO.TranslationGrothendieck

/-! Both joint-block bases transform by the same bijection of the distinct
highest weights. Elements of a singular stabilizer give no duplicate labels. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationBlockClasses
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetBlock JointFamilies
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
local notation "Wt" => H →ₗ[K] K
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "χ" => Center.centralCharacter H Δ
local notation "B₀" => RationalRootBaseTransport.base (rootSystem H) Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "dot" => Center.dotAction H Δ
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
local notation "B" => TranslationRootCosetBlock.Block H Δ
local notation "propB" => TranslationRootCosetBlock.property H Δ
local notation "J" => centralCategoryToO H Δ
local notation "V" => TranslationVermaFiltration.orbitVerma H Δ
local notation "S" => TranslationIntegralEquivalence.orbitSimple H Δ
attribute [local instance] TranslationHomological.translation_left TranslationHomological.translation_right
variable (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
  (r : Center.IntegralWeight H Δ (lam-mu))
  (C : (system H (lam+Center.rho H Δ)).Base)
  (D : (system H (mu+Center.rho H Δ)).Base)
  (hf : InFace H Δ lam mu C) (hr : InFace H Δ mu lam D)
local notation "F" => translation H Δ lam mu h
local notation "G" => translation H Δ mu lam r

open TranslationRootCosetFaceSign

theorem label_iff (x : Wt) :
    TranslationRootCosetBlock.label H Δ x = TranslationRootCosetBlock.label H Δ lam ↔
      ∃ w : W, w.val ∈ rootCosetStabilizer H (lam+ρ) ∧ dot w.val lam = x := by
  constructor
  · intro he
    have hc : χ x = χ lam := congrArg Prod.snd he
    obtain ⟨w,hw⟩ := (Center.centralCharacter_eq_iff_weylDotOrbit H Δ x lam).mp hc
    refine ⟨w,(dot_coset_iff H Δ lam w).mp ?_,hw⟩
    rw [hw]
    exact congrArg Prod.fst he
  · rintro ⟨w,hw,rfl⟩
    exact label_mem H Δ lam w hw

def weightMap (h : Center.IntegralWeight H Δ (mu-lam)) (x : Labels H Δ lam) :
    Labels H Δ mu :=
  let q := (label_iff H Δ lam x.val).mp x.property
  ⟨dot q.choose.val mu,label_mem H Δ mu _ (compatible_label H Δ lam mu h _ q.choose_spec.1)⟩

include C hf in
theorem weightMap_apply (x : Labels H Δ lam) (w : W) (hx : dot w.val lam = x.val) :
    (weightMap H Δ lam mu h x).val = dot w.val mu := by
  let q := (label_iff H Δ lam x.val).mp x.property
  exact dot_eq_target_of_source H Δ lam mu C hf q.choose w (q.choose_spec.2.trans hx.symm)

include D hr in
theorem weightMap_inverse (x : Labels H Δ lam) :
    weightMap H Δ mu lam r (weightMap H Δ lam mu h x) = x := by
  let q := (label_iff H Δ lam x.val).mp x.property
  apply Subtype.ext
  exact (weightMap_apply H Δ mu lam r D hr _ q.choose rfl).trans q.choose_spec.2

def weights (h : Center.IntegralWeight H Δ (mu-lam)) (r : Center.IntegralWeight H Δ (lam-mu))
    (hf : InFace H Δ lam mu C) (hr : InFace H Δ mu lam D) : Labels H Δ lam ≃ Labels H Δ mu where
  toFun := weightMap H Δ lam mu h
  invFun := weightMap H Δ mu lam r
  left_inv := weightMap_inverse H Δ lam mu h r D hr
  right_inv := weightMap_inverse H Δ mu lam r h C hf

theorem action_bases (x : Labels H Δ lam) :
    let f := action H Δ lam mu h r C D hf hr
    let y := weights H Δ lam mu C D h r hf hr x
    f (simpleBasis H Δ lam x) = simpleBasis H Δ mu y ∧
      f (vermaBasis H Δ lam x) = vermaBasis H Δ mu y := by
  obtain ⟨w,hw,hx⟩ := (label_iff H Δ lam x.val).mp x.property
  have hu := compatible_label H Δ lam mu h w hw
  have hs : x = ⟨_,label_mem H Δ lam w hw⟩ := Subtype.ext hx.symm
  have ht : weights H Δ lam mu C D h r hf hr x = ⟨_,label_mem H Δ mu w hu⟩ :=
    Subtype.ext (weightMap_apply H Δ lam mu h C hf x w hx)
  dsimp only
  rw [ht,hs,simpleBasis_apply H Δ lam w hw,simpleBasis_apply H Δ mu w hu,
    vermaBasis_apply H Δ lam w hw,vermaBasis_apply H Δ mu w hu]
  exact ⟨action_simple H Δ lam mu h r C D hf hr w hw,action_verma H Δ lam mu h r C D hf hr w hw⟩

end BGG.TranslationBlockClasses
