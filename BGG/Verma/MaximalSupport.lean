import BGG.Verma.IntegralRootEmbedding
import BGG.Verma.Irreducible
import BGG.CategoryO.HighestWeight
import Mathlib.Tactic

/-! Maximal weights of the entire support of an actual Verma submodule. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG
open Module
open scoped BigOperators Classical

/-- A nonempty set bounded above in the simple-root order has a maximal weight. -/
theorem exists_maximal_weight_of_bounded
    {K V I : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [Fintype I]
    (α : I → V) (hα : LinearIndependent K α) (μ : V) (S : Set V)
    (hne : S.Nonempty) (hbound : ∀ χ ∈ S, WeightLE (k:=K) α χ μ) :
    ∃ ν ∈ S, ∀ χ ∈ S, WeightLE (k:=K) α ν χ → χ = ν := by
  classical
  let Q (n : ℕ) : Prop := ∃ ν ∈ S, ∃ c : I →₀ ℕ,
    μ-ν = positiveCombination (k:=K) α c ∧ (∑ i, c i) = n
  have hex : ∃ n, Q n := by
    obtain ⟨ν,hν⟩ := hne
    obtain ⟨c,hc⟩ := hbound ν hν
    exact ⟨∑ i, c i,ν,hν,c,hc,rfl⟩
  obtain ⟨ν,hν,c,hc,hcn⟩ := Nat.find_spec hex
  refine ⟨ν,hν,?_⟩
  intro χ hχ hle
  obtain ⟨d,hd⟩ := hle
  obtain ⟨e,he⟩ := hbound χ hχ
  have hce : c=e+d := by
    apply positiveCombination_injective hα
    rw [map_add,← hc,← he,← hd]
    abel
  have hmin : Nat.find hex ≤ ∑ i, e i := Nat.find_min' hex ⟨χ,hχ,e,he,rfl⟩
  have hs : ∑ i, d i = 0 := by
    have hsum := congrArg (fun f : I →₀ ℕ => ∑ i, f i) hce
    simp only [Finsupp.add_apply,Finset.sum_add_distrib] at hsum
    omega
  have hd0 : d=0 := by
    ext i
    exact (Finset.sum_eq_zero_iff.mp hs) i (Finset.mem_univ i)
  simpa only [hd0,map_zero,sub_eq_zero] using hd

end BGG
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance] lieRingModule lieModule
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "M" => Space H Δ μ

/-- A nonzero actual enveloping submodule contains a nonzero ordinary weight vector. -/
theorem submodule_exists_weightVector (S : Submodule U M) (hS : S ≠ ⊥) :
    ∃ ν : H →ₗ[K] K, ∃ v : M, v ∈ S ∧ v ∈ LieModule.weightSpace M ν ∧ v ≠ 0 := by
  let T : LieSubmodule K H M :=
    { S.restrictScalars K with
      lie_mem := fun {h v} hv => S.smul_mem (UniversalEnvelopingAlgebra.ι K (h:L)) hv }
  obtain ⟨v,hv,hv0⟩ := S.ne_bot_iff.mp hS
  letI : Nontrivial T := ⟨⟨⟨v,hv⟩,0,fun he => hv0 (congrArg Subtype.val he)⟩⟩
  obtain ⟨ν,w,hw,hw0⟩ := ((weightSemisimple H Δ μ).submodule T).exists_nonzero_weightVector
  refine ⟨ν,w.val,w.property,?_,?_⟩
  · rw [LieModule.mem_weightSpace] at hw ⊢
    intro h
    exact congrArg Subtype.val (hw h)
  · intro he
    exact hw0 (Subtype.ext he)

/-- There is a nonzero vector at a maximal weight of the entire actual submodule support. -/
theorem submodule_exists_maximal_weight (S : Submodule U M) (hS : S ≠ ⊥) :
    ∃ ν : H →ₗ[K] K, ∃ v : M, v ∈ S ∧ v ∈ LieModule.weightSpace M ν ∧ v ≠ 0 ∧
      ∀ χ : H →ₗ[K] K, ∀ w : M, w ∈ S → w ∈ LieModule.weightSpace M χ → w ≠ 0 →
        WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) ν χ → χ=ν := by
  let W : Set (H →ₗ[K] K) := {χ | ∃ v : M, v ∈ S ∧ v ∈ LieModule.weightSpace M χ ∧ v ≠ 0}
  obtain ⟨ν,hν,hmax⟩ := exists_maximal_weight_of_bounded
    (fun i : Δ.support => (rootSystem H).root i) Δ.linearIndepOn_root μ W
    (by obtain ⟨χ,v,hv,hvw,hv0⟩ := submodule_exists_weightVector H Δ μ S hS
        exact ⟨χ,v,hv,hvw,hv0⟩)
    (by rintro χ ⟨v,hv,hvw,hv0⟩; exact weight_le_highest H Δ μ hvw hv0)
  obtain ⟨v,hv,hvw,hv0⟩ := hν
  refine ⟨ν,v,hv,hvw,hv0,?_⟩
  intro χ w hw hww hw0 hle
  exact hmax χ ⟨w,hw,hww,hw0⟩ hle

/-- At a maximal support weight, every higher positive-root weight space of the entire submodule vanishes. -/
theorem submodule_exists_positive_maximal_weight (S : Submodule U M) (hS : S ≠ ⊥) :
    ∃ ν : H →ₗ[K] K, ∃ v : M, v ∈ S ∧ v ∈ LieModule.weightSpace M ν ∧ v ≠ 0 ∧
      ∀ a : H.root, Δ.IsPos a → ∀ w : M, w ∈ S →
        w ∈ LieModule.weightSpace M (ν+(rootSystem H).root a) → w=0 := by
  obtain ⟨ν,v,hv,hvw,hv0,hmax⟩ := submodule_exists_maximal_weight H Δ μ S hS
  refine ⟨ν,v,hv,hvw,hv0,?_⟩
  intro a ha w hw hww
  by_contra hw0
  obtain ⟨c,hc⟩ := positive_root_combination H Δ a ha
  have hle : WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i)
      ν (ν+(rootSystem H).root a) := ⟨c,by simpa using hc⟩
  have he := hmax _ w hw hww hw0 hle
  have hz : (rootSystem H).root a = 0 := add_left_cancel (he.trans (add_zero ν).symm)
  exact (rootSystem H).ne_zero a hz

/-- A nonzero vector in a proper actual Verma submodule cannot have the original highest weight. -/
theorem weight_ne_highest_of_mem_proper (S : Submodule U M) (hS : S ≠ ⊤)
    {ν : H →ₗ[K] K} {v : M} (hv : v ∈ S) (hvw : v ∈ LieModule.weightSpace M ν)
    (hv0 : v ≠ 0) : ν ≠ μ := by
  intro he
  subst ν
  exact hv0 (CyclicWeight.proper_weight_eq_zero
    (HighestWeightQuotient.cyclic H (nPos H Δ) μ) μ
    (highestWeightSpace_eq_span H Δ μ) S hS hv hvw)

end BGG.Verma
