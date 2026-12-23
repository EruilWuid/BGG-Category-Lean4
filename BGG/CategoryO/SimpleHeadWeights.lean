import BGG.CategoryO.Simple
import BGG.CategoryO.Subobjects
import BGG.CategoryO.FiniteLengthTheorem
import BGG.Verma.SimpleSchur
import Mathlib.Order.WellFoundedSet

/-! Simple-head detection for the converse standard-filtration criterion. -/
noncomputable section
namespace BGG.StandardFiltrationCriterion
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M N : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]

/-- A nonzero map into a category-O module detects a simple quotient of the source
whose highest weight actually occurs in the target. The quotient is constructed
from the actual image of the map, not assumed among formal character factors. -/
theorem nonzero_hom_detects_simple_head_weight
    (hN : IsInCategoryO K L H (nPos H Δ) N)
    (f : M →ₗ[UniversalEnvelopingAlgebra K L] N) (hf : f ≠ 0) :
    ∃ ν : H →ₗ[K] K,
      (∃ g : M →ₗ[UniversalEnvelopingAlgebra K L] Verma.SimpleQuotient H Δ ν,
        Function.Surjective g) ∧
      ∃ v : N, v ≠ 0 ∧ ∀ h : H,
        UniversalEnvelopingAlgebra.ι K (h : L) • v = ν h • v := by
  have hx : ∃ x, f x ≠ 0 := by
    by_contra h
    apply hf
    ext x
    exact not_not.mp (fun hx => h ⟨x, hx⟩)
  obtain ⟨x, hx⟩ := hx
  let c : f.range := ⟨f x, LinearMap.mem_range_self f x⟩
  have hc : c ≠ 0 := fun he => hx (congrArg (fun z : f.range => (z : N)) he)
  letI : Nontrivial f.range := ⟨⟨c, 0, hc⟩⟩
  letI : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
  have hR := hN.submodule f.range
  letI : Module.Finite (UniversalEnvelopingAlgebra K L) f.range := hR.1
  obtain ⟨J, hJ⟩ := IsCoatomic.exists_coatom
    (α := Submodule (UniversalEnvelopingAlgebra K L) f.range)
  letI : IsSimpleModule (UniversalEnvelopingAlgebra K L) (f.range ⧸ J) :=
    isSimpleModule_iff_isCoatom.mpr hJ
  obtain ⟨ν, ⟨e⟩⟩ := (hR.quotient J).exists_simpleQuotient_equiv H Δ
  let q : f.range →ₗ[UniversalEnvelopingAlgebra K L] Verma.SimpleQuotient H Δ ν :=
    e.toLinearMap.comp J.mkQ
  have hq : Function.Surjective q := e.surjective.comp J.mkQ_surjective
  refine ⟨ν, ⟨q.comp f.rangeRestrict, hq.comp f.surjective_rangeRestrict⟩, ?_⟩
  letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := f.range)
  letI := lieModuleOfEnveloping (k := K) (g := L) (M := f.range)
  letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := Verma.SimpleQuotient H Δ ν)
  letI := lieModuleOfEnveloping (k := K) (g := L) (M := Verma.SimpleQuotient H Δ ν)
  have hgen : Verma.simpleGenerator H Δ ν ∈
      LieModule.weightSpace (Verma.SimpleQuotient H Δ ν) ν := by
    apply (LieModule.mem_weightSpace _ _).mpr
    exact Verma.simpleGenerator_weight H Δ ν
  obtain ⟨v, hv, hvq⟩ := exists_weight_preimage hR.2.1
    ((envelopingLinearMapToLie q).restrictLie H) hq ν hgen
  refine ⟨v.val, ?_, ?_⟩
  · intro he
    have hv0 : v = 0 := Subtype.ext he
    apply Verma.simpleGenerator_ne_zero H Δ ν
    rw [← hvq, hv0, map_zero]
  · intro h
    exact congrArg Subtype.val ((LieModule.mem_weightSpace _ _).mp hv h)

/-- Excluding maps to simple quotients at every occurring target weight excludes
all maps to the target. This supplies the Hom vanishing step of the criterion. -/
theorem hom_eq_zero_of_simple_head_exclusion
    (hN : IsInCategoryO K L H (nPos H Δ) N)
    (hexclude : ∀ ν : H →ₗ[K] K,
      (∃ v : N, v ≠ 0 ∧ ∀ h : H,
        UniversalEnvelopingAlgebra.ι K (h : L) • v = ν h • v) →
      ∀ g : M →ₗ[UniversalEnvelopingAlgebra K L] Verma.SimpleQuotient H Δ ν, g = 0)
    (f : M →ₗ[UniversalEnvelopingAlgebra K L] N) : f = 0 := by
  by_contra hf
  obtain ⟨ν, ⟨g, hg⟩, hv⟩ := nonzero_hom_detects_simple_head_weight H Δ hN f hf
  have hgz := hexclude ν hv g
  obtain ⟨x, hx⟩ := hg (Verma.simpleGenerator H Δ ν)
  rw [hgz, LinearMap.zero_apply] at hx
  exact Verma.simpleGenerator_ne_zero H Δ ν hx.symm

universe uM
/-- Only finitely many highest weights can label simple quotients of an actual
category-O module. The proof uses its proved finite length, not an assumed flag. -/
theorem finite_simple_head_weights
    {X : Type uM} [AddCommGroup X] [Module K X]
    [Module (UniversalEnvelopingAlgebra K L) X]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) X]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K X]
    (hX : IsInCategoryO K L H (nPos H Δ) X) :
    ∃ S : Finset (H →ₗ[K] K), ∀ ν
      (g : X →ₗ[UniversalEnvelopingAlgebra K L] Verma.SimpleQuotient H Δ ν),
      g ≠ 0 → ν ∈ S := by
  classical
  letI : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
  have aux : ∀ {Y : Type uM} [AddCommGroup Y] [Module (UniversalEnvelopingAlgebra K L) Y],
      IsFiniteLength (UniversalEnvelopingAlgebra K L) Y →
      ∀ [Module K Y] [IsScalarTower K (UniversalEnvelopingAlgebra K L) Y]
        [SMulCommClass (UniversalEnvelopingAlgebra K L) K Y],
      IsInCategoryO K L H (nPos H Δ) Y →
      ∃ S : Finset (H →ₗ[K] K), ∀ ν
        (g : Y →ₗ[UniversalEnvelopingAlgebra K L] Verma.SimpleQuotient H Δ ν),
        g ≠ 0 → ν ∈ S := by
    intro Y _ _ hY
    induction hY with
    | of_subsingleton =>
      intro _ _ _ hY
      refine ⟨∅, ?_⟩
      intro ν g hg
      exact (hg (Subsingleton.elim _ _)).elim
    | @of_simple_quotient Y _ _ Q _ hQ ih =>
      intro _ _ _ hY
      obtain ⟨S, hS⟩ := ih (hY.submodule Q)
      obtain ⟨μ, ⟨e⟩⟩ := (hY.quotient Q).exists_simpleQuotient_equiv H Δ
      refine ⟨insert μ S, ?_⟩
      intro ν g hg
      by_cases hr : g.comp Q.subtype = 0
      · have hker : Q ≤ g.ker := by
          intro x hx
          exact LinearMap.congr_fun hr ⟨x, hx⟩
        let d := Q.liftQ g hker
        let t := d.comp e.symm.toLinearMap
        have ht : t ≠ 0 := by
          intro ht0
          apply hg
          ext x
          have he : t (e (Q.mkQ x)) = g x := by
            change d (e.symm (e (Q.mkQ x))) = g x
            rw [LinearEquiv.symm_apply_apply]
            rfl
          rw [ht0, LinearMap.zero_apply] at he
          exact he.symm
        have heq : μ = ν := by
          by_contra hne
          exact ht (Verma.simple_hom_eq_zero_of_ne H Δ μ ν hne t)
        exact Finset.mem_insert.mpr (Or.inl heq.symm)
      · exact Finset.mem_insert.mpr (Or.inr (hS ν (g.comp Q.subtype) hr))
  exact aux (hX.isFiniteLength H Δ) hX

/-- A nonzero category-O module has a minimal simple-head weight. All maps to
strictly lower simple modules vanish, and the chosen simple quotient is actual. -/
theorem exists_minimal_simple_head [Nontrivial M]
    (hM : IsInCategoryO K L H (nPos H Δ) M) :
    ∃ lam : H →ₗ[K] K,
      (∃ f : M →ₗ[UniversalEnvelopingAlgebra K L] Verma.SimpleQuotient H Δ lam,
        Function.Surjective f) ∧
      ∀ ν : H →ₗ[K] K,
        WeightLE (k := K) (fun a : Δ.support => (rootSystem H).root a) ν lam →
        ν ≠ lam → ∀ g : M →ₗ[UniversalEnvelopingAlgebra K L] Verma.SimpleQuotient H Δ ν,
          g = 0 := by
  classical
  letI : PartialOrder (H →ₗ[K] K) := rootWeightOrder Δ
  let T : Set (H →ₗ[K] K) := {ν | ∃ g : M →ₗ[UniversalEnvelopingAlgebra K L]
    Verma.SimpleQuotient H Δ ν, g ≠ 0}
  obtain ⟨S, hS⟩ := finite_simple_head_weights H Δ hM
  have hT : T.Finite := S.finite_toSet.subset (by
    intro ν hν
    obtain ⟨g, hg⟩ := hν
    exact hS ν g hg)
  have hid : (LinearMap.id : M →ₗ[UniversalEnvelopingAlgebra K L] M) ≠ 0 := by
    intro he
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    exact hx (LinearMap.congr_fun he x)
  obtain ⟨ν, ⟨f, hf⟩, _⟩ := nonzero_hom_detects_simple_head_weight H Δ hM
    (LinearMap.id : M →ₗ[UniversalEnvelopingAlgebra K L] M) hid
  have hfn : f ≠ 0 := by
    intro he
    obtain ⟨x, hx⟩ := hf (Verma.simpleGenerator H Δ ν)
    rw [he, LinearMap.zero_apply] at hx
    exact Verma.simpleGenerator_ne_zero H Δ ν hx.symm
  obtain ⟨lam, hlam, hmin⟩ := hT.exists_minimal ⟨ν, ⟨f, hfn⟩⟩
  obtain ⟨q, hq⟩ := hlam
  letI := Verma.simpleQuotient_isSimple H Δ lam
  refine ⟨lam, ⟨q, LinearMap.surjective_of_ne_zero hq⟩, ?_⟩
  intro μ hμ hne g
  by_contra hg
  exact hne (le_antisymm hμ (hmin ⟨g, hg⟩ hμ))
end BGG.StandardFiltrationCriterion

