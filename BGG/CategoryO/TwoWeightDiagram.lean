import BGG.CategoryO.TwoWeightClassification
import BGG.CategoryO.TwoWeightCover
import BGG.CategoryO.TwoWeightDualQuotient
import BGG.CategoryO.ProjectiveVermaCriterion

/-! From a two-weight central fibre to the diagram used in §3.12. -/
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
local notation "DV" => HighestWeightDuality.dualVermaObj H Δ (τ) (hτ)
variable {lam μ : H →ₗ[K] K}

/-- The cover is self-dual, so it is injective as well as projective. -/
theorem Pair.large_self_dual (h : Pair H Δ lam μ) :
    Nonempty ((F).obj (Opposite.op (P μ)) ≅ P μ) :=
  AntidominantProjectiveDuality.self_dual_of_integral_antidominant H Δ μ
    h.integral (h.no_wall H Δ)

theorem Pair.large_injective (h : Pair H Δ lam μ) : Injective (P μ) := by
  let := P_projective H Δ μ
  obtain ⟨e⟩ := h.large_self_dual H Δ
  exact Injective.of_iso e ((chevalleyEquivalence H Δ).map_injective_iff _ |>.mpr inferInstance)

theorem dual_verma_injective (hp : Projective (VM lam)) : Injective (DV lam) :=
  ((chevalleyEquivalence H Δ).map_injective_iff (Opposite.op (VM lam))).mpr inferInstance

/-- A Verma with a simple radical cannot itself be simple. -/
theorem not_simple_of_atom (ha : IsAtom (Verma.maximalSubmodule H Δ lam)) :
    ¬ IsSimpleModule U (VM lam).obj := by
  intro hs
  let : IsSimpleModule U (Verma.Space H Δ lam) := hs
  rcases eq_bot_or_eq_top (Verma.maximalSubmodule H Δ lam) with hb|ht
  · exact ha.ne_bot hb
  · exact (Verma.maximalSubmodule_isCoatom H Δ lam).ne_top ht

/-- All arrows and lifting properties of the classification diagram follow
from the two labels, projectivity of the upper Verma and its simple radical. -/
theorem Pair.diagram (h : Pair H Δ lam μ)
    (hp : Projective (VM lam)) (ha : IsAtom (Verma.maximalSubmodule H Δ lam)) :
    Nonempty (Diagram (L₀ lam) (L₀ μ) (VM lam) (P μ) (DV lam)) := by
  obtain ⟨i,hi,he⟩ := h.radical H Δ
  obtain ⟨e⟩ := h.large_self_dual H Δ
  obtain ⟨r,hr,hrk⟩ := dual_quotient H Δ μ i (cov μ).q hi (cov μ).surjective he e
  let : IsSimpleModule U (L₀ μ).obj := Verma.simpleQuotient_isSimple H Δ μ
  have hm : ∀ Z : Submodule U (P μ).obj, Z ≠ ⊤ → Z ≤ i.hom.hom.range := by
    rw [← he]
    exact (cov μ).proper_le_kernel H Δ
  have htop : r.hom.hom.ker ≠ ⊤ := by
    intro ht
    have hn : i.hom.hom.range ≠ ⊥ := by
      intro hz
      apply Verma.generator_ne_zero H Δ lam
      apply hi
      rw [LinearMap.range_eq_bot.mp hz]
      rfl
    have heq := (hrk.le_iff_eq hn).mp (le_top.trans ht.ge)
    exact ((cov μ).kernel_isCoatom H Δ).ne_top (he.trans (heq.trans ht))
  have hlt : r.hom.hom.ker < i.hom.hom.range := by
    apply lt_of_le_of_ne (hm _ htop)
    intro hz
    rw [hz] at hrk
    let : IsSimpleModule U i.hom.hom.range := isSimpleModule_iff_isAtom.mpr hrk
    exact not_simple_of_atom H Δ ha (IsSimpleModule.congr (LinearEquiv.ofInjective i.hom.hom hi))
  have hk : (vermaHead H Δ lam).hom.hom.ker = Verma.maximalSubmodule H Δ lam :=
    Submodule.ker_mkQ _
  refine ⟨⟨vermaHead H Δ lam,(cov μ).q,i,r,(Verma.maximalSubmodule H Δ lam).mkQ_surjective,
    (cov μ).surjective,hi,hr,he,?_,?_,hm,hrk.ne_bot,hlt,hp,P_projective H Δ μ,
    h.large_injective H Δ,dual_verma_injective H Δ hp⟩⟩
  · rwa [hk]
  · rw [hk]
    exact Verma.proper_le_maximalSubmodule H Δ lam

end BGG.TwoWeight
