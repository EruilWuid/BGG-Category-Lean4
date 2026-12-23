import BGG.Weight.WeylFacetOrbit
import BGG.Weight.FacetTopology

/-! Weyl stabilizers of faces, their closures and regular points. -/
set_option Elab.async false
noncomputable section
namespace BGG.Weight.WeylFacet
open BGG.RootWords BGG.Weight.FacetSigns Module
open scoped Classical
variable {ι k M N : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  [Fintype ι] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  (P : RootPairing ι k M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (B : P.Base)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "A" => walls P B

omit [LinearOrder k] [IsStrictOrderedRing k] [Fintype ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] in
theorem opposite_evaluation (a : ι) (x : M) :
    P.coroot' (P.reflectionPerm a a) x = -P.coroot' a x := by
  change P.toLinearMap x (P.coroot (P.reflectionPerm a a)) = -(P.toLinearMap x (P.coroot a))
  rw [RootPairing.coroot_reflectionPerm,P.coreflection_apply_self,map_neg]

theorem zero_on_closure {x y : M} (hy : y ∈ weak (A) x) (a : ι)
    (ha : P.coroot' a x = 0) : P.coroot' a y = 0 := by
  have hh := (mem_weak_iff (A) x y).mp hy
  by_cases hp : B.IsPos a
  · exact (hh ⟨a,hp⟩).2.2 ha
  · let := P.indexNeg
    have hn : B.IsPos (P.reflectionPerm a a) := (RootPairing.Base.IsPos.neg_iff_not B a).mpr hp
    have he : P.coroot' (P.reflectionPerm a a) y = 0 :=
      (hh ⟨_,hn⟩).2.2 (by change P.coroot' (P.reflectionPerm a a) x = 0; rw [opposite_evaluation,ha,neg_zero])
    rw [opposite_evaluation,neg_eq_zero] at he
    exact he

theorem fixes_weak_iff (g : P.weylGroup) (x : M) :
    g • x = x ↔ ∀ y ∈ weak (A) x, g • y = y :=
  ⟨fun hx y hy => fixes_of_zero_walls P B x y g hx (zero_on_closure P B hy),
    fun h => h x (upper_subset_weak _ x (facet_subset_upper _ x (mem_facet _ x)))⟩

theorem fixes_facet_iff (g : P.weylGroup) (x : M) :
    g • x = x ↔ ∀ y ∈ facet (A) x, g • y = y :=
  ⟨fun hx y hy => (fixes_weak_iff P B g x).mp hx y (upper_subset_weak _ x (facet_subset_upper _ x hy)),
    fun h => h x (mem_facet _ x)⟩

theorem fixes_closure_iff [TopologicalSpace k] [OrderTopology k] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul k M] (hA : ∀ i, Continuous (walls P B i))
    (g : P.weylGroup) (x : M) :
    g • x = x ↔ ∀ y ∈ closure (facet (A) x), g • y = y := by
  rw [closure_eq_weak _ hA]
  exact fixes_weak_iff P B g x

theorem regular_all {x : M} (h : regular (A) x) (a : ι) : P.coroot' a x ≠ 0 := by
  by_cases hp : B.IsPos a
  · exact h ⟨a,hp⟩
  · let := P.indexNeg
    have hn : B.IsPos (P.reflectionPerm a a) := (RootPairing.Base.IsPos.neg_iff_not B a).mpr hp
    intro he
    exact h ⟨_,hn⟩ (by change P.coroot' (P.reflectionPerm a a) x = 0; rw [opposite_evaluation,he,neg_zero])

theorem regular_faithful (x : M) (hx : regular (A) x) (g h : P.weylGroup)
    (he : g • x = h • x) : g = h := by
  have hfix : (h⁻¹*g) • x = x := by rw [mul_smul,he,inv_smul_smul]
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  apply LinearEquiv.ext
  intro y
  have hy := fixes_of_zero_walls P B x y (h⁻¹*g) hfix
    (fun i hi => (regular_all P B hx i hi).elim)
  rw [mul_smul] at hy
  change g • y = h • y
  simpa only [smul_inv_smul] using congrArg (fun z : M => h • z) hy

theorem unique_dominant_translate (x : M) (hx : regular (A) x) :
    ∃! w : P.weylGroup, ∀ i : B.support, 0 < P.coroot' i (w • x) := by
  obtain ⟨w,hw⟩ := exists_dominant P B x
  refine ⟨w,?_,?_⟩
  · intro i
    apply lt_of_le_of_ne (hw i)
    rw [coroot_smul]
    exact (regular_all P B hx _).symm
  · intro v hv
    apply regular_faithful P B x hx
    have hv' : dominant P B (v • x) := fun i => (hv i).le
    exact dominant_unique P B hv' hw (w*v⁻¹) (by rw [mul_smul,inv_smul_smul])

end BGG.Weight.WeylFacet
