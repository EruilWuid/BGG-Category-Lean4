import BGG.CategoryO.TranslationRootCosetHeadSocle
import BGG.CategoryO.TranslationCharacters

/-! Single-wall character doubling in arbitrary joint blocks. -/

noncomputable section

namespace BGG.TranslationRootCosetSingleWall

open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetUpperClosure TranslationRootCosetProjective
open TranslationCharacters TranslationVermaFiltration Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "ρ" => Center.rho H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

/-- Vanishing on the Verma characters of a joint central and root-coset fiber
implies vanishing on its simple characters. -/
theorem apply_simple_eq_zero_of_joint_verma (ν : H →ₗ[K] K)
    (φ : characterLattice H Δ →ₗ[ℤ] characterLattice H Δ)
    (h : ∀ η, Center.centralCharacter H Δ η = Center.centralCharacter H Δ ν →
      rootCosetOf H η = rootCosetOf H ν → φ (vermaCharacterBasis H Δ η) = 0) :
    φ (simpleCharacterBasis H Δ ν) = 0 := by
  letI := rootWeightOrder Δ
  let S := {η : H →ₗ[K] K | Center.centralCharacter H Δ η = Center.centralCharacter H Δ ν ∧
    rootCosetOf H η = rootCosetOf H ν}
  have hS : S.Finite := (Center.centralCharacter_fiber_finite H Δ
    (Center.harishChandraInvariantHom_surjective H Δ) ν).subset (fun _ h => h.1)
  have hν : ν ∈ S := ⟨rfl,rfl⟩
  apply hS.isWF.induction hν
  intro η hη ih
  obtain ⟨weights,he,hw⟩ := Verma.exists_lower_simple_character_expansion H Δ η
  have hrel : vermaCharacterBasis H Δ η =
      simpleCharacterBasis H Δ η + (weights.map (simpleCharacterBasis H Δ)).sum := by
    apply Subtype.ext
    change (vermaCharacterBasis H Δ η).val = (simpleCharacterBasis H Δ η).val +
      (characterLattice H Δ).subtype (weights.map (simpleCharacterBasis H Δ)).sum
    rw [map_list_sum,List.map_map]
    simpa only [vermaCharacterBasis_val,simpleCharacterBasis_val,Function.comp_def,
      Submodule.subtype_apply] using he
  have hsum : (weights.map (φ ∘ simpleCharacterBasis H Δ)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨ζ,hζ,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hle,hne,hχ⟩ := hw ζ hζ
    have hcoset := (Verma.coset_eq_of_weightLE H Δ hle).symm.trans hη.2
    exact ih ζ ⟨hχ.trans hη.1,hcoset⟩ (lt_of_le_of_ne hle hne)
  have hz := h η hη.1 hη.2
  rw [hrel,map_add,map_list_sum,List.map_map,hsum,add_zero] at hz
  exact hz

variable (lam mu : H →ₗ[K] K)

local notation "P" => system H (lam + Center.rho H Δ)
local notation "G" => rootCosetStabilizer H (lam + Center.rho H Δ)

/-- Reverse translation at the single relative wall gives exactly the two actual Verma characters. -/
theorem reverse_verma_character (B : (rationalPairing H).Base)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base) (hf : InFace H Δ lam mu C)
    (i : C.support)
    (hi : (mu+ρ) ((rootSystem H).coroot i.val.val) = 0)
    (hu : ∀ j : C.support, (mu+ρ) ((rootSystem H).coroot j.val.val)=0 → j=i)
    (hr : (lam+ρ) ((rootSystem H).coroot i.val.val) ≠ 0)
    (g : G) (hg : upperWalls H Δ lam mu g) :
    let v := g*reflection H Δ lam C i
    let χ := Center.centralCharacter H Δ lam
    let ψ := Center.centralCharacter H Δ mu
    let A := blockVerma H Δ ψ (Center.dotAction H Δ g.val mu)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam g) mu))
    let R := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
    objCharacter H Δ ((centralCategoryToO H Δ χ).obj (R.obj A)) =
      vermaCharacterBasis H Δ (Center.dotAction H Δ g.val lam) +
        vermaCharacterBasis H Δ (Center.dotAction H Δ v.val lam) := by
  let A := blockVerma H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ g.val mu)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam g) mu))
  let R := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
  obtain ⟨a,p,ha,hp,he,_⟩ := reverse_verma_sequence H Δ lam mu B h C hf i hi hu hr g hg
  apply Subtype.ext
  rw [Submodule.coe_add,vermaCharacterBasis_val,vermaCharacterBasis_val]
  change BGG.formalCharacter H (R.obj A).obj = _
  rw [add_comm]
  exact (R.obj A).property.1.formalCharacter_add_of_exact H Δ a p ha hp he

/-- On each actual simple in the target joint block, reverse then forward single-wall translation
doubles the formal character. -/
theorem simple_character_double (B : (rationalPairing H).Base)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base) (hf : InFace H Δ lam mu C)
    (i : C.support)
    (hi : (mu+ρ) ((rootSystem H).coroot i.val.val) = 0)
    (hu : ∀ j : C.support, (mu+ρ) ((rootSystem H).coroot j.val.val)=0 → j=i)
    (hr : (lam+ρ) ((rootSystem H).coroot i.val.val) ≠ 0) (g : G) :
    let ψ := Center.centralCharacter H Δ mu
    let S := orbitSimple H Δ mu (label H Δ lam g)
    let R := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
    let T := translation H Δ lam mu h
    let ν := Center.dotAction H Δ g.val mu
    objCharacter H Δ ((centralCategoryToO H Δ ψ).obj (T.obj (R.obj S))) =
      simpleCharacterBasis H Δ ν + simpleCharacterBasis H Δ ν := by
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let h' := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let T := translation H Δ lam mu h
  let R := translation H Δ mu lam h'
  let a : T ⊣ R := TranslationAdjunction.adjunction H Δ lam mu h h'
  let b : R ⊣ T := TranslationAdjunction.adjunction H Δ mu lam h' h
  letI : T.IsLeftAdjoint := a.isLeftAdjoint
  letI : T.IsRightAdjoint := b.isRightAdjoint
  letI : R.IsLeftAdjoint := b.isLeftAdjoint
  letI : R.IsRightAdjoint := a.isRightAdjoint
  let ν := Center.dotAction H Δ g.val mu
  let J := centralCategoryToO H Δ ψ
  obtain ⟨F,hF⟩ := exists_block_characterMap H Δ χ ψ T
  obtain ⟨D,hD⟩ := exists_block_characterMap H Δ ψ χ R
  let E : characterLattice H Δ →ₗ[ℤ] characterLattice H Δ := F.comp D - (LinearMap.id+LinearMap.id)
  have hfwd (v : W) : F (vermaCharacterBasis H Δ (Center.dotAction H Δ v.val lam)) =
      vermaCharacterBasis H Δ (Center.dotAction H Δ v.val mu) := by
    let A := blockVerma H Δ χ (Center.dotAction H Δ v.val lam)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ v lam))
    obtain ⟨e⟩ := TranslationRootCosetVerma.translated_verma H Δ B lam mu h C hf v
    simpa only [A,J,χ,ψ,objCharacter_blockVerma] using (hF A).trans (objCharacter_eq_of_iso H Δ (J.mapIso e))
  have hG : (G) = rootCosetStabilizer H mu := by
    rw [rootCosetStabilizer_add_rho H Δ,rootCosetStabilizer_eq_of_compatible H Δ lam mu h]
  have hν := (Verma.central_and_coset_eq_iff_stabilizer_dot H Δ ν mu).mpr ⟨g.val,hG ▸ g.property,rfl⟩
  have he (ν' : H →ₗ[K] K) (hχ : Center.centralCharacter H Δ ν' = Center.centralCharacter H Δ ν)
      (hq : rootCosetOf H ν' = rootCosetOf H ν) : E (vermaCharacterBasis H Δ ν') = 0 := by
    obtain ⟨t,ht,htν⟩ := (Verma.central_and_coset_eq_iff_stabilizer_dot H Δ ν' mu).mp
      ⟨hχ.trans hν.1,hq.trans hν.2⟩
    let v : G := ⟨t,hG.symm ▸ ht⟩
    obtain ⟨η,⟨j,_,hjt,hju⟩,_⟩ := existsUnique_surviving_weight H Δ lam mu h C hf v
    let νj := Center.dotAction H Δ j.val mu
    have hjν : νj=ν' := hjt.trans htν
    let A := blockVerma H Δ ψ νj
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam j) mu))
    have hd := (hD A).trans (reverse_verma_character H Δ lam mu B h C hf i hi hu hr j hju)
    rw [objCharacter_blockVerma] at hd
    have hs : Center.dotAction H Δ (j*reflection H Δ lam C i).val mu = νj :=
      paired_target H Δ lam mu C i hi j
    rw [← hjν]
    change F (D (vermaCharacterBasis H Δ νj)) -
      (vermaCharacterBasis H Δ νj + vermaCharacterBasis H Δ νj) = 0
    have hf₁ : F (vermaCharacterBasis H Δ (Center.dotAction H Δ j.val lam)) =
        vermaCharacterBasis H Δ νj := hfwd (label H Δ lam j)
    have hf₂ : F (vermaCharacterBasis H Δ (Center.dotAction H Δ (j*reflection H Δ lam C i).val lam)) =
        vermaCharacterBasis H Δ (Center.dotAction H Δ (j*reflection H Δ lam C i).val mu) :=
      hfwd (label H Δ lam (j*reflection H Δ lam C i))
    rw [hd,map_add,hf₁,hf₂,hs,sub_self]
  have hz := apply_simple_eq_zero_of_joint_verma H Δ ν E he
  let S := orbitSimple H Δ mu (label H Δ lam g)
  have hs := hD S
  rw [objCharacter_orbitSimple] at hs
  change F (D (simpleCharacterBasis H Δ ν)) -
    (simpleCharacterBasis H Δ ν + simpleCharacterBasis H Δ ν) = 0 at hz
  have hadd := sub_eq_zero.mp hz
  change D (simpleCharacterBasis H Δ ν) = _ at hs
  rw [hs,hF] at hadd
  exact hadd

end BGG.TranslationRootCosetSingleWall

