import BGG.CategoryO.TwoStepVermaFlag
import BGG.CategoryO.ProjectiveHom
import BGG.CategoryO.ProjectiveCentralBlock
import BGG.CategoryO.VermaFlagCentralCharacter
import BGG.Verma.AntidominantIntegralFlag

/-! Determining the radical of the large projective cover in a two-weight central block. -/
set_option Elab.async false
noncomputable section
namespace BGG.TwoWeight
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "hτ" => Chevalley.rootAntiInvolution_cartan H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
open CategoryODuality
local notation "F" => CategoryTheory.Equivalence.functor (chevalleyEquivalence H Δ)
local notation "VM" => CategoryO.vermaObject H Δ
local notation "L₀" => NativeVermaExtensions.simpleObj H Δ
local notation "P" => ProjectiveClassification.P H Δ
open ProjectiveClassification
local notation "cc" => Center.centralCharacter H Δ
local notation "cov" => simpleCover H Δ

/-- A central fibre consisting of two distinct labels, the second integral
and antidominant. All of these properties will be computed in rank one. -/
structure Pair (lam μ : Wt) : Prop where
  ne : μ ≠ lam
  integral : Center.IntegralWeight H Δ μ
  simple : IsSimpleModule U (Verma.Space H Δ μ)
  fiber : ∀ η : Wt, cc η = cc μ ↔ η = μ ∨ η = lam

variable {lam μ : H →ₗ[K] K}

theorem Pair.no_wall (h : Pair H Δ lam μ) :
    ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0 < n →
      (μ + Center.rho H Δ) ((rootSystem H).coroot a) ≠ (n : K) :=
  (Verma.simple_iff_no_positive_wall H Δ μ).mp h.simple

theorem Pair.large_flag (h : Pair H Δ lam μ) (G : VermaFiltration (M := (P μ).obj) H Δ) :
    G.multiplicity μ = 1 ∧ G.multiplicity lam = 1 ∧
    ∀ j : Fin G.length, G.label j = μ ∨ G.label j = lam := by
  have hv := Verma.antidominantIntegral_projective_flag H Δ μ h.integral (h.no_wall H Δ) G
  refine ⟨(hv μ).trans (ite_eq_left rfl), (hv lam).trans (ite_eq_left ((h.fiber lam).mpr (.inr rfl))), ?_⟩
  intro j
  exact (h.fiber _).mp (G.label_centralCharacter H Δ (cc μ) (P_hasGeneralizedCentralCharacter H Δ μ) j)

/-- The nonsplit two-Verma sequence, with the dominant Verma on the left. -/
theorem Pair.cover_sequence (h : Pair H Δ lam μ) :
    ∃ i : Verma.Space H Δ lam →ₗ[U] (P μ).obj, ∃ p : (P μ).obj →ₗ[U] Verma.Space H Δ μ,
      Function.Injective i ∧ Function.Surjective p ∧ Function.Exact i p ∧
      ¬ ∃ r : (P μ).obj →ₗ[U] Verma.Space H Δ lam, r.comp i = LinearMap.id := by
  obtain ⟨G⟩ := P_has_vermaFiltration H Δ μ
  obtain ⟨hμ,hl,hg⟩ := h.large_flag H Δ G
  apply StandardFiltration.two_step_nonsplit H Δ G μ lam h.ne hμ hl hg
  intro f
  let a : P μ ⟶ L₀ lam := ObjectProperty.homMk (ModuleCat.ofHom f)
  exact congrArg (fun z : P μ ⟶ L₀ lam => z.hom.hom)
    (ProjectiveHom.P_hom_simple_eq_zero_of_ne H Δ μ lam h.ne a)

/-- The image in the previous sequence is the actual kernel of the
canonical projective cover, independently of a choice of section. -/
theorem Pair.radical (h : Pair H Δ lam μ) :
    ∃ i : VM lam ⟶ P μ, Function.Injective i.hom.hom ∧
      (cov μ).q.hom.hom.ker = i.hom.hom.range := by
  obtain ⟨i,p,hi,hp,he,_⟩ := h.cover_sequence H Δ
  let : IsSimpleModule U (Verma.Space H Δ μ) := h.simple
  let : IsSimpleModule U (L₀ μ).obj := Verma.simpleQuotient_isSimple H Δ μ
  have hc : IsCoatom p.ker :=
    isSimpleModule_iff_isCoatom.mp (IsSimpleModule.congr (p.quotKerEquivOfSurjective hp))
  have hk : (cov μ).q.hom.hom.ker = p.ker :=
    (hc.le_iff_eq ((cov μ).kernel_isCoatom H Δ).ne_top).mp
      ((cov μ).proper_le_kernel H Δ _ hc.ne_top)
  refine ⟨ObjectProperty.homMk (ModuleCat.ofHom i),hi,?_⟩
  exact hk.trans he.linearMap_ker_eq

end BGG.TwoWeight
