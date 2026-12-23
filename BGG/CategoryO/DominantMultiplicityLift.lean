import BGG.CategoryO.TranslationSurvivingMultiplicity
import BGG.Verma.ShiftedDominantEmbeddings
import BGG.Verma.AntidominantIntegralFlag
import BGG.Jantzen.DeformationNondegeneracy

/-! A composition multiplicity in a shifted dominant integral Verma can
be read in the regular principal Verma. Section 5.1 uses this observation
to test the converse of the multiplicity-free exercise. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationExercises
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationVermaFiltration
open TranslationRootCosetFacet Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
  RationalIntegralSubsystem.integralAnisotropic
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "ρ" => Center.rho H Δ
local notation "Wt" => H →ₗ[K] K
local notation "χ" => Center.centralCharacter H Δ
local notation "B₀" => RationalRootBaseTransport.base (rootSystem H) Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "dot" => Center.dotAction H Δ
local notation "Φ" => rootSystem H
local notation "C" => RationalIntegralSubsystem.base H Δ (0+ρ)
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

theorem principal_face (lam : Wt) (hd : DominantIntegral H Δ (lam + ρ)) :
    InFace H Δ 0 lam (C) := by
  have hp (i : (C).support) : Δ.IsPos i.val.val := by
    have hi := (C).isPos_of_mem_support i.property
    apply (integralAmbientBase_isPos_iff H Δ (0+ρ) i.val).mp
    exact (RationalRootBaseTransport.isPos_iff _ _ i.val).mp hi
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [LinearMap.add_apply,LinearMap.zero_apply,zero_add]
    obtain ⟨n,_,hn⟩ := Jantzen.Deformation.rho_positive_coroot H Δ _ (hp i)
    exact ⟨n,hn⟩
  · intro i
    exact Verma.ShiftedDominantEmbeddings.positive_coroot_nat H Δ lam hd _ (hp i)
  · intro i hi
    obtain ⟨n,hn,he⟩ := Jantzen.Deformation.rho_positive_coroot H Δ _ (hp i)
    rw [LinearMap.add_apply,LinearMap.zero_apply,zero_add,he] at hi
    exact (Nat.cast_ne_zero.mpr hn.ne' hi).elim

theorem translate_unmoved (lam : Wt) (h : Center.IntegralWeight H Δ (lam - 0))
    (hf : InFace H Δ 0 lam (C)) :
    Nonempty ((translation H Δ 0 lam h).obj (blockVerma H Δ (χ 0) 0 rfl) ≅
      blockVerma H Δ (χ lam) lam rfl) := by
  have he := TranslationRootCosetVerma.translated_verma H Δ (B₀) 0 lam h (C) hf 1
  simpa only [show (1 : W).val = 1 from rfl, Center.dotAction_one] using he

theorem lift_to_principal (lam μ : Wt) (hi : Center.IntegralWeight H Δ lam)
    (hd : DominantIntegral H Δ (lam + ρ))
    (hm : 0 < characterMultiplicity H Δ (Verma.isInCategoryO H Δ lam) μ) :
    ∃ ν : Wt, characterMultiplicity H Δ (Verma.isInCategoryO H Δ 0) ν =
        characterMultiplicity H Δ (Verma.isInCategoryO H Δ lam) μ := by
  have hχ := Verma.centralCharacter_eq_of_characterMultiplicity_pos H Δ lam μ hm
  obtain ⟨w,hw⟩ := (Center.centralCharacter_eq_iff_weylDotOrbit H Δ μ lam).mp hχ
  have h : Center.IntegralWeight H Δ (lam - 0) := by rwa [sub_zero]
  let g : rootCosetStabilizer H (0+ρ) :=
    ⟨w.val,by
      rw [zero_add]
      exact Verma.weylGroup_le_rootCosetStabilizer_of_integral H Δ (ρ)
        (Center.integralWeight_of_dominantIntegral H Δ (Center.rho_dominantIntegral H Δ)) w.property⟩
  have hf := principal_face H Δ lam hd
  obtain ⟨_,⟨v,_,hv,hv'⟩,_⟩ :=
    TranslationRootCosetProjective.existsUnique_surviving_weight H Δ 0 lam h (C) hf g
  let M := blockVerma H Δ (χ 0) 0 rfl
  let T := translation H Δ 0 lam h
  have hcount := block_multiplicity H Δ 0 lam h (C) hf v hv' M
  obtain ⟨e⟩ := translate_unmoved H Δ lam h hf
  let t := ((centralCategoryInclusion H Δ (χ lam)).mapIso e).toLinearEquiv
  have hEq := ProjectiveMultiplicity.characterMultiplicity_equiv H Δ
    (T.obj M).property.1 (Verma.isInCategoryO H Δ lam) t
  refine ⟨dot v.val 0,hcount.trans ?_⟩
  have hlabel : dot v.val lam = μ := hv.trans hw
  rw [hlabel,hEq]

end BGG.TranslationExercises
