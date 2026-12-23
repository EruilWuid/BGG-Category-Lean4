import BGG.Weight.FacetSigns
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.OrderClosed

/-! The weak sign description is exactly the topological closure of a facet
for continuous wall functionals on a topological vector space. -/
set_option Elab.async false
noncomputable section
namespace BGG.Weight.FacetSigns
open scoped Classical
variable {ι k E : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  [AddCommGroup E] [Module k E] (A : ι → E →ₗ[k] k)
set_option maxHeartbeats 1500000

theorem ray_mem_facet {x y : E} (hy : y ∈ weak A x) {t : k} (ht : 0 < t) :
    y + t • x ∈ facet A x := by
  have hw := (mem_weak_iff A x y).mp hy
  constructor
  · ext i
    change 0 < A i (y+t • x) ↔ 0 < A i x
    rw [map_add,map_smul,smul_eq_mul]
    constructor
    · intro hp
      by_contra! hn
      have hny : A i y ≤ 0 := le_of_not_gt fun h => hn.not_gt (hy.1 (show i ∈ positive A y from h))
      exact hp.not_ge (add_nonpos hny (mul_nonpos_of_nonneg_of_nonpos ht.le hn))
    · exact fun h => add_pos_of_nonneg_of_pos ((hw i).1 h) (mul_pos ht h)
  · ext i
    change A i (y+t • x) < 0 ↔ A i x < 0
    rw [map_add,map_smul,smul_eq_mul]
    constructor
    · intro hn
      by_contra! hp
      have hpy : 0 ≤ A i y := le_of_not_gt fun h => hp.not_gt (hy.2 (show i ∈ negative A y from h))
      exact hn.not_ge (add_nonneg hpy (mul_nonneg ht.le hp))
    · exact fun h => add_neg_of_nonpos_of_neg ((hw i).2.1 h) (mul_neg_of_pos_of_neg ht h)

variable [TopologicalSpace k] [OrderTopology k] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul k E]

theorem weak_subset_closure (x : E) : weak A x ⊆ closure (facet A x) := by
  intro y hy
  let f := fun t : k => y + t • x
  have hm : Set.MapsTo f (Set.Ioi 0) (facet A x) := fun _ ht => ray_mem_facet A hy ht
  have hc : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have h₀ : (0:k) ∈ closure (Set.Ioi 0) := by rw [closure_Ioi]; exact le_rfl
  simpa only [f,zero_smul,add_zero] using hm.closure hc h₀

omit [IsStrictOrderedRing k] [ContinuousAdd E] [ContinuousSMul k E] in
theorem closure_subset_weak (ha : ∀ i, Continuous (A i)) (x : E) :
    closure (facet A x) ⊆ weak A x := by
  intro y hy
  constructor
  · intro i hi
    change 0 < A i y at hi
    change 0 < A i x
    by_contra! hx
    have hs : facet A x ⊆ {z | A i z ≤ 0} :=
      fun z hz => (nonpositive_on_facet A x i).mpr hx z hz
    exact hi.not_ge (closure_minimal hs (isClosed_le (ha i) continuous_const) hy)
  · intro i hi
    change A i y < 0 at hi
    change A i x < 0
    by_contra! hx
    have hs : facet A x ⊆ {z | 0 ≤ A i z} := by
      intro z hz
      exact le_of_not_gt (fun h => hx.not_gt (hz.2.le (show i ∈ negative A z from h)))
    exact hi.not_ge (closure_minimal hs (isClosed_le continuous_const (ha i)) hy)

theorem closure_eq_weak (ha : ∀ i, Continuous (A i)) (x : E) :
    closure (facet A x) = weak A x :=
  Set.Subset.antisymm (closure_subset_weak A ha x) (weak_subset_closure A x)

theorem closure_union (ha : ∀ i, Continuous (A i)) (x : E) :
    closure (facet A x) = ⋃ y ∈ {z | positive A z ⊆ positive A x ∧ negative A z ⊆ negative A x},
      facet A y :=
  (closure_eq_weak A ha x).trans (weak_union A x)

end BGG.Weight.FacetSigns
