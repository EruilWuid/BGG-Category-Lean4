import BGG.CategoryO.TranslationFiberIndex
import BGG.CategoryO.TranslationOnCategory

/-! §7.12, character of the round trip through the less singular block.
The scalar is the exact relative index, including at nonintegral weights. -/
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


include h in
theorem return_verma (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C)
    (F : (X) →ₗ[ℤ] (X))
    (hF : ∀ v : W, F (vermaCharacterBasis H Δ (dot v.val lam)) =
      vermaCharacterBasis H Δ (dot v.val mu)) (w : W) :
    F (ch ((J (χ lam)).obj ((R).obj (V mu w)))) =
      (N) • vermaCharacterBasis H Δ (dot w.val mu) := by
  obtain ⟨A,f,hl,ht,_,_,hn⟩ := reverse_labels H Δ lam mu h hr C hf w
  have he : ch ((J (χ lam)).obj ((R).obj (V mu w))) =
      ∑ i : Fin A.length, vermaCharacterBasis H Δ (A.label i) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [vermaCharacterBasis_val]
    exact A.verma_character H Δ ((R).obj (V mu w)).property.1
  rw [he,map_sum]
  calc
    _ = ∑ _i : Fin A.length, vermaCharacterBasis H Δ (dot w.val mu) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hl,hF,ht]
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,hn]

theorem round_trip (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C)
    (M : CentralCategory H Δ (χ mu)) :
    ch ((J (χ mu)).obj ((T).obj ((R).obj M))) = (N) • ch ((J (χ mu)).obj M) := by
  obtain ⟨F,hF,hw⟩ := translation_character_map H Δ lam mu h C hf
  let : (R).IsLeftAdjoint := (TranslationAdjunction.adjunction H Δ mu lam hr h).isLeftAdjoint
  let : (R).IsRightAdjoint := (TranslationAdjunction.adjunction H Δ lam mu h hr).isRightAdjoint
  obtain ⟨G,hG⟩ := exists_block_characterMap H Δ (χ mu) (χ lam) (R)
  let L' := F.comp G - (N) • (LinearMap.id : (X) →ₗ[ℤ] (X))
  have ht (w : W) : L' (vermaCharacterBasis H Δ (dot w.val mu)) = 0 := by
    have he := hG (V mu w)
    rw [TranslationVermaFiltration.orbitVerma,objCharacter_blockVerma] at he
    change G _ = ch ((J (χ lam)).obj ((R).obj (V mu w))) at he
    change F (G (vermaCharacterBasis H Δ (dot w.val mu))) - (N) • vermaCharacterBasis H Δ (dot w.val mu) = 0
    rw [he,return_verma H Δ lam mu h hr C hf F hw,sub_self]
  have he := central_character_test H Δ mu L' ht M
  change F (G (ch ((J (χ mu)).obj M))) - (N) • ch ((J (χ mu)).obj M) = 0 at he
  rwa [hG,hF,sub_eq_zero] at he

theorem projected_round_trip (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C)
    (M : O) :
    ch ((TranslationOnCategory.functor H Δ lam mu h).obj
      ((TranslationOnCategory.functor H Δ mu lam hr).obj M)) =
        (N) • ch ((J (χ mu)).obj ((projection H Δ (χ mu)).obj M)) := by
  let A := (projection H Δ (χ mu)).obj M
  let B := (R).obj A
  have ht : Center.centralCharacterSpace (M:=B.obj) (χ lam) = ⊤ :=
    Submodule.eq_top_iff'.mpr (CentralProjectionHom.mem_component H Δ _ B)
  let e : (projection H Δ (χ lam)).obj ((J (χ lam)).obj B) ≅ B :=
    ObjectProperty.isoMk _ (LinearEquiv.ofTop _ ht).toModuleIso
  exact (objCharacter_eq_of_iso H Δ ((J (χ mu)).mapIso ((T).mapIso e))).trans
    (round_trip H Δ lam mu h hr C hf A)

end BGG.TranslationFiber
