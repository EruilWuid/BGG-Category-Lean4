import BGG.CategoryO.TranslationCosetFormula
import BGG.CategoryO.TranslationRootCosetLongest

/-! The flag statement refers to the projective with the longest-product
label obtained by translation. It holds for every choice of its flag. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationFiber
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
local notation "X" => characterLattice H Δ
local notation "J" => centralCategoryToO H Δ
local notation "ch" => objCharacter H Δ
open TranslationRootCosetFaceSign TranslationExercises
local notation "st" => MulAction.stabilizer (RootPairing.weylGroup (rootSystem H))
local notation "V" => TranslationVermaFiltration.orbitVerma H Δ
variable (lam mu : H →ₗ[K] K)
variable (h : Center.IntegralWeight H Δ (mu-lam)) (hr : Center.IntegralWeight H Δ (lam-mu))
local notation "T" => translation H Δ lam mu h
local notation "R" => translation H Δ mu lam hr
local notation "N" => index H Δ lam mu

local notation "Q" => FiberQuot (RootPairing.weylGroup (rootSystem H)) (lam+Center.rho H Δ) (mu+Center.rho H Δ)
local notation "fwt" => fiberWeight (RootPairing.weylGroup (rootSystem H)) (lam+Center.rho H Δ) (mu+Center.rho H Δ)

open TranslationRootCosetSingleWall
local notation "P" => system H (lam + Center.rho H Δ)
local notation "I" => {a : H.root // IntegralRoot H (lam + Center.rho H Δ) a}
local notation "S" => RootPairing.rootSpan (integralRootPairing H (lam + Center.rho H Δ)) ℚ
local notation "G" => rootCosetStabilizer H (lam + Center.rho H Δ)
local instance longestFlagFintype : Fintype I := Fintype.ofFinite _


include h hr in
theorem all_reverse_flags (C : (P).Base) (hf : InFace H Δ lam mu C) (w : W)
    (Y : CentralCategory H Δ (χ lam)) (e : (R).obj (V mu w) ≅ Y) :
    Nonempty (VermaFiltration (M:=Y.obj) H Δ) ∧
      ∀ (F : VermaFiltration (M:=Y.obj) H Δ) (ν : Wt),
      F.multiplicity ν = if ∃ u : st (mu+ρ), dot (w*u.val).val lam = ν then 1 else 0 := by
  obtain ⟨A,b,hb⟩ := reverse_coset_flag H Δ lam mu h hr C hf w
  let d := ((centralCategoryToO H Δ (χ lam) ⋙ categoryOInclusion K L H (nPos H Δ)).mapIso e).toLinearEquiv
  let D : VermaFiltration (M:=Y.obj) H Δ := A.transport d
  refine ⟨⟨D⟩,fun F ν => ?_⟩
  rw [F.verma_multiplicity_independent H Δ D Y.property.1 ν]
  change Nat.card {i : Fin A.length // A.label i = ν} = _
  rw [← cosetWeight_range H Δ lam mu w ν]
  split
  · rename_i hs
    obtain ⟨z,rfl⟩ := hs
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨b.symm z,?_⟩,?_⟩
    · rw [hb,b.apply_symm_apply]
    · rintro ⟨j,hj⟩
      apply Subtype.ext
      exact b.injective ((cosetWeight_injective H Δ lam mu w ((hb j).symm.trans hj)).trans
        (b.apply_symm_apply z).symm)
  · rename_i hn
    let : IsEmpty {i : Fin A.length // A.label i = ν} :=
      ⟨fun i => hn ⟨b i.val,(hb _).symm.trans i.property⟩⟩
    exact Nat.card_of_isEmpty

include h in
theorem longest_projective_flags (C : (P).Base) (hf : InFace H Δ lam mu C)
    (hC : ∀ a : I, C.IsPos a → ¬ Δ.IsPos a.val) :
    ∃ (g s : G) (y : S) (r : (P).weylGroup),
      r • y = y ∧
      (∀ v : (P).weylGroup, v • y = y → RootWords.length (P) C v ≤ RootWords.length (P) C r) ∧
      (∀ x : S, (RootWords.longest (P) C • x).val = g.val • x.val) ∧
      (∀ x : S, (r • x).val = s.val • x.val) ∧
      (∀ a : I, algebraMap ℚ K ((P).coroot' a y) = (mu+ρ) ((rootSystem H).coroot a.val)) ∧
      let ν := dot (g*s).val lam
      let Y := ProjectiveClassification.P H Δ ν
      Nonempty (VermaFiltration (M:=Y.obj) H Δ) ∧
        ∀ (F : VermaFiltration (M:=Y.obj) H Δ) (t : Wt),
        F.multiplicity t = if ∃ u : st (mu+ρ), dot (g.val*u.val.val) lam = t then 1 else 0 := by
  obtain ⟨g,s,y,r,hy,hmax,hg,hs,ha,⟨e⟩⟩ :=
    longest_product_projective H Δ lam mu (B₀) h C hf hC
  refine ⟨g,s,y,r,hy,hmax,hg,hs,ha,?_⟩
  let rev := TranslationAdjunction.reverseCompatible H Δ lam mu h
  exact all_reverse_flags H Δ lam mu h rev C hf (label H Δ lam g) _ e

end BGG.TranslationFiber
