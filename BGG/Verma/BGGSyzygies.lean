import BGG.Verma.WeakBGGRegularSplitting
import BGG.CategoryO.StandardFiltrationCriterionExt

/-! The actual short exact syzygy rows of the regular integral BGG resolution in category O. -/
noncomputable section
namespace BGG.Verma.BGGSyzygies
open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open WeakBGGRegularResolution WeakBGGRegularSplitting StandardFiltrationCriterion
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
attribute [local instance] WeakBGGTerms.borelModule WeakBGGTerms.borelTower WeakBGGTerms.borelComm
attribute [local instance] termSMul termModule termTower termComm
local instance syzygyNoetherian : IsNoetherianRing (UniversalEnvelopingAlgebra K L) :=
  enveloping_isNoetherianRing
set_option maxHeartbeats 2400000

/-- The augmented endpoint and the actual images of the BGG differentials. -/
def cycleObj : ℕ → CategoryO.{u,u,u} K L H (nPos H Δ)
  | 0 => NativeVermaExtensions.simpleObj H Δ lam
  | n+1 => criterionObj H Δ (((term_mem H Δ lam hlam n).submodule _).submodule
      (LinearMap.range (differential H Δ lam n)))

/-- The inclusion of the next image into the current BGG term. -/
def includeCycle (n : ℕ) : cycleObj H Δ lam hlam (n+1) ⟶ termObj H Δ lam hlam n :=
  ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.range (differential H Δ lam n)).subtype)

/-- The augmentation in degree zero and the image-restricted differential thereafter. -/
def toCycle : ∀ n, termObj H Δ lam hlam n ⟶ cycleObj H Δ lam hlam n
  | 0 => ObjectProperty.homMk (ModuleCat.ofHom (augmentation H Δ lam))
  | n+1 => ObjectProperty.homMk (ModuleCat.ofHom (differential H Δ lam n).rangeRestrict)

theorem cycle_zero (n : ℕ) : includeCycle H Δ lam hlam n ≫ toCycle H Δ lam hlam n = 0 := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  cases n with
  | zero =>
    change augmentation H Δ lam x.val = 0
    exact ((exact_zero H Δ lam hlam) x.val).mpr x.property
  | succ n =>
    apply Subtype.ext
    change differential H Δ lam n x.val = 0
    exact ((exact_succ H Δ lam hlam n) x.val).mpr x.property

/-- The short exact row with middle object the degree-n projected term. -/
def row (n : ℕ) : ShortComplex (CategoryO.{u,u,u} K L H (nPos H Δ)) :=
  ShortComplex.mk (includeCycle H Δ lam hlam n) (toCycle H Δ lam hlam n)
    (cycle_zero H Δ lam hlam n)

theorem row_shortExact (n : ℕ) : (row H Δ lam hlam n).ShortExact := by
  apply ShortExact.reflects_shortExact_of_faithful
    (categoryOInclusion K L H (nPos H Δ))
  apply ModuleCat.shortComplex_shortExact
  · intro x
    have hr : (∃ z : (LinearMap.range (differential H Δ lam n)), z.val = x) ↔
        ∃ y, differential H Δ lam n y = x := by
      constructor
      · rintro ⟨z,rfl⟩
        exact z.property
      · rintro ⟨y,rfl⟩
        exact ⟨⟨_,LinearMap.mem_range_self _ y⟩,rfl⟩
    refine Iff.trans ?_ hr.symm
    cases n with
    | zero => exact (exact_zero H Δ lam hlam) x
    | succ n =>
      have h := (exact_succ H Δ lam hlam n) x
      change (differential H Δ lam n).rangeRestrict x = 0 ↔ _
      exact (Iff.intro (fun hz => congrArg Subtype.val hz) Subtype.ext).trans h
  · exact Subtype.val_injective
  · cases n with
    | zero => exact augmentation_surjective H Δ lam hlam
    | succ n =>
      rintro ⟨_,x,hx⟩
      exact ⟨x,Subtype.ext hx⟩

end BGG.Verma.BGGSyzygies
