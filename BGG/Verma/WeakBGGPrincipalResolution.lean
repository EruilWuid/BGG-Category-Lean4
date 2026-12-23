import BGG.Verma.WeakBGGRelativeExactness
import BGG.Verma.WeakBGGTermCategoryO
import BGG.CategoryO.CentralProjectionFullFlag
import BGG.CategoryO.FiniteLengthTheorem

noncomputable section
namespace BGG.Verma.WeakBGGPrincipalResolution
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Center
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] WeakBGGAugmentation.trivialModule WeakBGGAugmentation.trivialTower
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

abbrev character : Subalgebra.center K (UniversalEnvelopingAlgebra K L) → K := centralCharacter H Δ 0

abbrev Term (n : ℕ) := generalizedCentralSpace (M := WeakBGGTerms.Term H Δ n) (character H Δ)

def differential (n : ℕ) : Term H Δ (n+1) →ₗ[UniversalEnvelopingAlgebra K L] Term H Δ n :=
  CentralProjectionExact.restrictMap (WeakBGGRelativeBoundary.differential H Δ n) (character H Δ)

theorem exact_succ (n : ℕ) : Function.Exact (differential H Δ (n+1)) (differential H Δ n) :=
  CentralProjectionExact.restrict_exact H Δ (WeakBGGTermCategoryO.term_mem H Δ (n+2))
    (WeakBGGTermCategoryO.term_mem H Δ (n+1)) _ _ (WeakBGGRelativeChain.exact_at_succ H Δ n) _

theorem squared (n : ℕ) : (differential H Δ n).comp (differential H Δ (n+1)) = 0 :=
  LinearMap.ext fun x => (exact_succ H Δ n).apply_apply_eq_zero x

def augmentation : Term H Δ 0 →ₗ[UniversalEnvelopingAlgebra K L] K :=
  (WeakBGGExteriorZero.augmentation H Δ).comp (Term H Δ 0).subtype

set_option maxHeartbeats 450000 in theorem exact_zero : Function.Exact (differential H Δ 0) (augmentation H Δ) := by
  intro x
  constructor
  · intro hx
    have hk : x.val ∈ LinearMap.ker (WeakBGGExteriorZero.augmentation H Δ) := hx
    have hr := (WeakBGGRelativeChain.exact_at_zero H Δ).ge hk
    obtain ⟨y, hy⟩ := hr
    refine ⟨CentralProjectionExact.projection H Δ (WeakBGGTermCategoryO.term_mem H Δ 1) _ y, ?_⟩
    change CentralProjectionExact.restrictMap _ _ _ = x
    rw [CentralProjectionExact.naturality H Δ _ (WeakBGGTermCategoryO.term_mem H Δ 0), hy,
      CentralProjectionExact.projection_mem H Δ _ x.property]
  · rintro ⟨y, rfl⟩
    have hk := LinearMap.mem_range_self (WeakBGGRelativeBoundary.differential H Δ 0) y.val
    change WeakBGGExteriorZero.augmentation H Δ (WeakBGGRelativeBoundary.differential H Δ 0 y.val) = 0
    exact (WeakBGGRelativeChain.exact_at_zero H Δ).le hk

theorem augmentation_surjective : Function.Surjective (augmentation H Δ) := by
  let e := WeakBGGExteriorZero.termZeroEquiv H Δ
  intro k
  obtain ⟨x, hx⟩ := WeakBGGExteriorZero.augmentation_surjective H Δ k
  have htop := CentralProjectionVermaFlags.matching_top H Δ (0 : H →ₗ[K] K)
  have hm : e x ∈ generalizedCentralSpace (M := Space H Δ 0) (character H Δ) := htop ▸ Submodule.mem_top
  have h := CentralProjectionExact.preserves e.symm.toLinearMap (character H Δ) (e x) hm
  exact ⟨⟨x, by simpa using h⟩, hx⟩

theorem exists_principalFlag (n : ℕ) :
    ∃ G : VermaFiltration (M := Term H Δ n) H Δ,
      (∀ w : (rootSystem H).weylGroup, G.multiplicity (dotAction H Δ w.val 0) =
        if n = RootWords.length (rootSystem H) Δ w then 1 else 0) ∧
      ∀ μ, 0 < G.multiplicity μ → ∃ w : (rootSystem H).weylGroup,
        dotAction H Δ w.val 0 = μ ∧ RootWords.length (rootSystem H) Δ w = n := by
  obtain ⟨F, _, _, hF⟩ := WeakBGGTerms.exists_flag H Δ n
  obtain ⟨G,hG⟩ := CentralProjectionFullFlag.exists_projectedFlag H Δ (character H Δ)
    (WeakBGGTermCategoryO.term_mem H Δ n) F
  have hw (w : (rootSystem H).weylGroup) : G.multiplicity (dotAction H Δ w.val 0) =
      if n = RootWords.length (rootSystem H) Δ w then 1 else 0 := by
    rw [hG, if_pos (funext fun z => (centralCharacter_weyl_dotAction H Δ w 0 z).symm)]
    change F.multiplicity (w.val.weightEquiv (0 + rho H Δ) - rho H Δ) = _
    rw [zero_add]
    exact hF w
  refine ⟨G, hw, ?_⟩
  intro μ hp
  have hc : character H Δ = (centralCharacter H Δ μ : _ → K) := by
    by_contra hn
    rw [hG, if_neg hn] at hp
    omega
  obtain ⟨w, hwμ⟩ := (centralCharacter_eq_iff_weylDotOrbit H Δ μ 0).mp
    (AlgHom.ext fun z => (congrFun hc z).symm)
  refine ⟨w, hwμ, ?_⟩
  rw [← hwμ, hw] at hp
  split at hp <;> omega

end BGG.Verma.WeakBGGPrincipalResolution
