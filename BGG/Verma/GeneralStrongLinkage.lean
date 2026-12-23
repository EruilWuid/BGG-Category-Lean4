import BGG.Verma.StrongLinkage
import BGG.Verma.RootEmbeddingDensity
import BGG.Weight.DotBruhat

/-! The arbitrary-weight sufficient half of the actual BGG theorem. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- A directed positive-root step gives an actual embedding at every highest weight. -/
theorem strongLinkageStep_embeds {μ lam : H →ₗ[K] K}
    (h : StrongLinkageStep H Δ μ lam) : Embeds H Δ μ lam := by
  obtain ⟨a,ha,n,_,hn,rfl⟩ := h
  exact embeds_positive_root H Δ lam a ha n hn

/-- Humphreys 5.1(a), first implication, for arbitrary weights and actual Verma modules. -/
theorem strongLinkage_embeds {μ lam : H →ₗ[K] K}
    (h : StrongLinkage H Δ μ lam) : Embeds H Δ μ lam := by
  induction h with
  | refl => exact Embeds.refl H Δ _
  | tail h hs ih => exact ih.trans H Δ (strongLinkageStep_embeds H Δ hs)

/-- Humphreys 5.1(a), second implication, in terms of actual composition multiplicities. -/
theorem characterMultiplicity_pos_of_strongLinkage {μ lam : H →ₗ[K] K}
    (h : StrongLinkage H Δ μ lam) :
    0 < characterMultiplicity H Δ (isInCategoryO H Δ lam) μ :=
  characterMultiplicity_pos_of_embeds H Δ (strongLinkage_embeds H Δ h)

/-- Bruhat comparison gives actual embeddings on a regular antidominant integral dot orbit. -/
theorem embeds_of_weylBruhatLE {lam : H →ₗ[K] K}
    (hlam : Weight.RegularAntidominantIntegral H Δ lam)
    {u v : RootPairing.weylGroup (rootSystem H)} (h : Weight.WeylBruhatLE H Δ u v) :
    Embeds H Δ (Center.dotAction H Δ u.val lam) (Center.dotAction H Δ v.val lam) :=
  strongLinkage_embeds H Δ (Weight.strongLinkage_of_weylBruhatLE H Δ hlam h)

/-- Bruhat comparison gives positive actual simple multiplicity on that dot orbit. -/
theorem characterMultiplicity_pos_of_weylBruhatLE {lam : H →ₗ[K] K}
    (hlam : Weight.RegularAntidominantIntegral H Δ lam)
    {u v : RootPairing.weylGroup (rootSystem H)} (h : Weight.WeylBruhatLE H Δ u v) :
    0 < characterMultiplicity H Δ (isInCategoryO H Δ (Center.dotAction H Δ v.val lam))
      (Center.dotAction H Δ u.val lam) :=
  characterMultiplicity_pos_of_embeds H Δ (embeds_of_weylBruhatLE H Δ hlam h)

end BGG.Verma
