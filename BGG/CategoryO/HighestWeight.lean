import BGG.CategoryO.WeightSubmodule
import BGG.CategoryO.Basic
import BGG.Lie.RootTriangular
import BGG.Verma.HighestWeight
import BGG.Weight.Order
import Mathlib.Order.Preorder.Finite
import Mathlib.RingTheory.Noetherian.Basic

/-! Highest weights in finite weight spaces and Cartan stability of positive cyclic spaces. -/
noncomputable section
namespace BGG
open Module
variable {K H M I : Type*} [Field K] [CharZero K] [LieRing H] [LieAlgebra K H]
  [LieRing.IsNilpotent H] [AddCommGroup M] [Module K M]
  [LieRingModule H M] [LieModule K H M]

/-- A finite-dimensional weight module has a maximal weight for any independent simple roots.
Every operator shifting weights by a simple root kills a vector of maximal weight. -/
theorem exists_weight_vector_killed_by_raising [Module.Finite K M]
    (α : I → H →ₗ[K] K) (hα : LinearIndependent K α) (E : I → M →ₗ[K] M)
    (hshift : ∀ i (χ : H →ₗ[K] K) x, x ∈ LieModule.weightSpace M χ →
      E i x ∈ LieModule.weightSpace M (χ + α i))
    (hweight : ∃ χ : H →ₗ[K] K, (LieModule.weightSpace M χ).toSubmodule ≠ ⊥) :
    ∃ χ : H →ₗ[K] K, ∃ x : M, x ≠ 0 ∧ x ∈ LieModule.weightSpace M χ ∧ ∀ i, E i x = 0 := by
  classical
  let := weightOrder α hα
  let W : Set (H →ₗ[K] K) := {χ | (LieModule.weightSpace M χ).toSubmodule ≠ ⊥}
  have hfinite : W.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (weightSpaces_iSupIndep K H M)
  obtain ⟨χ, hχ, hmax⟩ := hfinite.exists_maximal hweight
  obtain ⟨x, hx, hx0⟩ := (LieModule.weightSpace M χ).toSubmodule.ne_bot_iff.mp hχ
  refine ⟨χ, x, hx0, hx, ?_⟩
  intro i
  by_contra he
  have hmem : χ + α i ∈ W := (LieModule.weightSpace M (χ + α i)).toSubmodule.ne_bot_iff.mpr ⟨E i x, hshift i χ x hx, he⟩
  have hle : χ ≤ χ + α i := weightLE_add_simpleRoot α χ i
  have heq : χ + α i = χ := le_antisymm (hmax hmem hle) hle
  have hz : α i = 0 := add_left_cancel (heq.trans (add_zero χ).symm)
  exact hα.ne_zero i hz

end BGG

namespace BGG
variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- A subalgebra normalized by H generates an H-stable cyclic space from an H-weight vector. -/
theorem cartan_stable_lieSpan_weightVector (H N : LieSubalgebra K L)
    (hnorm : ∀ h : H, ∀ x : N, ⁅(h : L), (x : L)⁆ ∈ N)
    (μ : H →ₗ[K] K) (v : M) (hv : v ∈ LieModule.weightSpace M μ)
    (h : H) {w : M} (hw : w ∈ LieSubmodule.lieSpan K N ({v} : Set M)) :
    ⁅(h : L), w⁆ ∈ LieSubmodule.lieSpan K N ({v} : Set M) := by
  induction hw using LieSubmodule.lieSpan_induction with
  | mem w hw =>
    have heq : w = v := hw
    subst w
    change ⁅h, v⁆ ∈ _
    rw [(LieModule.mem_weightSpace μ v).mp hv h]
    exact Submodule.smul_mem _ _ (LieSubmodule.subset_lieSpan rfl)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [lie_add]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [lie_smul]
    exact Submodule.smul_mem _ r hx
  | lie x y hy ih =>
    change ⁅(h : L), ⁅(x : L), y⁆⁆ ∈ _
    rw [leibniz_lie]
    exact add_mem
      ((LieSubmodule.lieSpan K N ({v} : Set M)).lie_mem
        (x := ⟨⁅(h : L), (x : L)⁆, hnorm h x⟩) hy)
      ((LieSubmodule.lieSpan K N ({v} : Set M)).lie_mem (x := x) ih)

/-- A root vector shifts ordinary Cartan weights by its root. -/
theorem lie_mem_weightSpace_of_root (H : LieSubalgebra K L)
    (α μ : H →ₗ[K] K) (e : L)
    (he : ∀ h : H, ⁅(h : L), e⁆ = α h • e)
    {v : M} (hv : v ∈ LieModule.weightSpace M μ) :
    ⁅e, v⁆ ∈ LieModule.weightSpace M (μ + α) := by
  rw [LieModule.mem_weightSpace]
  intro h
  change ⁅(h : L), ⁅e, v⁆⁆ = (μ h + α h) • ⁅e, v⁆
  have hvh : ⁅(h : L), v⁆ = μ h • v := (LieModule.mem_weightSpace μ v).mp hv h
  rw [leibniz_lie, he h, smul_lie, hvh, lie_smul]
  simp [add_smul, add_comm]

end BGG



namespace BGG
variable {K L M I : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- Local finiteness turns a weight vector into a weight vector killed by all specified
positive simple-root operators. -/
theorem exists_weight_vector_killed_by_positive_generators
    (H N : LieSubalgebra K L) [LieRing.IsNilpotent H]
    (hnorm : ∀ h : H, ∀ x : N, ⁅(h : L), (x : L)⁆ ∈ N)
    (α : I → H →ₗ[K] K) (hα : LinearIndependent K α) (e : I → N)
    (he : ∀ i (h : H), ⁅(h : L), (e i : L)⁆ = α i h • (e i : L))
    (hloc : LocallyFinite K N M)
    (μ : H →ₗ[K] K) (v : M) (hv : v ∈ LieModule.weightSpace M μ) (hv0 : v ≠ 0) :
    ∃ χ : H →ₗ[K] K, ∃ x : M, x ≠ 0 ∧ x ∈ LieModule.weightSpace M χ ∧
      ∀ i, ⁅(e i : L), x⁆ = 0 := by
  classical
  let P := LieSubmodule.lieSpan K N ({v} : Set M)
  let S : LieSubmodule K H M :=
    { P.toSubmodule with
      lie_mem := fun {h w} hw => cartan_stable_lieSpan_weightVector H N hnorm μ v hv h hw }
  let : Module.Finite K S := hloc v
  let E : I → S →ₗ[K] S := fun i =>
    { toFun x := ⟨⁅(e i : L), (x : M)⁆, P.lie_mem (x := e i) x.property⟩
      map_add' x y := Subtype.ext (lie_add (e i : L) (x : M) (y : M))
      map_smul' r x := Subtype.ext (lie_smul r (e i : L) (x : M)) }
  have hshift (i : I) (χ : H →ₗ[K] K) (x : S) (hx : x ∈ LieModule.weightSpace S χ) :
      E i x ∈ LieModule.weightSpace S (χ + α i) := by
    have hx' : (x : M) ∈ LieModule.weightSpace M χ := by
      rw [LieModule.mem_weightSpace] at hx ⊢
      intro h
      exact congrArg Subtype.val (hx h)
    have ht := lie_mem_weightSpace_of_root H (α i) χ (e i : L) (he i) hx'
    rw [LieModule.mem_weightSpace] at ht ⊢
    intro h
    exact Subtype.ext (ht h)
  let vS : S := ⟨v, LieSubmodule.subset_lieSpan rfl⟩
  have hvS : vS ∈ LieModule.weightSpace S μ := by
    rw [LieModule.mem_weightSpace]
    intro h
    exact Subtype.ext ((LieModule.mem_weightSpace μ v).mp hv h)
  have hvS0 : vS ≠ 0 := fun h => hv0 (congrArg Subtype.val h)
  obtain ⟨χ, x, hx0, hx, hkill⟩ := exists_weight_vector_killed_by_raising α hα E hshift
    ⟨μ, (LieModule.weightSpace S μ).toSubmodule.ne_bot_iff.mpr ⟨vS, hvS, hvS0⟩⟩
  refine ⟨χ, x, fun h => hx0 (Subtype.ext h), ?_, ?_⟩
  · rw [LieModule.mem_weightSpace] at hx ⊢
    intro h
    exact congrArg Subtype.val (hx h)
  · intro i
    exact congrArg Subtype.val (hkill i)

end BGG


namespace BGG
variable {K L M I : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- An element annihilated by Lie generators is annihilated by their generated subalgebra. -/
theorem lie_eq_zero_of_mem_lieSpan_generators (e : I → L) (v : M)
    (he : ∀ i, ⁅e i, v⁆ = 0) {x : L}
    (hx : x ∈ LieSubalgebra.lieSpan K L (Set.range e)) : ⁅x, v⁆ = 0 := by
  let S : LieSubalgebra K L :=
    { carrier := {x | ⁅x, v⁆ = 0}
      add_mem' := by
        intro x y hx hy
        change ⁅x + y, v⁆ = 0
        rw [add_lie, hx, hy, add_zero]
      zero_mem' := zero_lie v
      smul_mem' := by
        intro r x hx
        change ⁅r • x, v⁆ = 0
        rw [smul_lie, hx, smul_zero]
      lie_mem' := by
        intro x y hx hy
        change ⁅⁅x, y⁆, v⁆ = 0
        change ⁅x, v⁆ = 0 at hx
        change ⁅y, v⁆ = 0 at hy
        simp only [lie_lie, hx, hy, lie_zero, sub_self] }
  have hle : LieSubalgebra.lieSpan K L (Set.range e) ≤ S := by
    apply LieSubalgebra.lieSpan_le.mpr
    rintro _ ⟨i, rfl⟩
    exact he i
  exact hle hx

end BGG

namespace BGG
variable {K H M : Type*} [Field K] [LieRing H] [LieAlgebra K H]
  [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]

/-- A nonzero ordinary weight module contains a nonzero weight vector. -/
theorem WeightSemisimple.exists_nonzero_weightVector [Nontrivial M]
    (h : WeightSemisimple K H M) :
    ∃ χ : H →ₗ[K] K, ∃ v : M, v ∈ LieModule.weightSpace M χ ∧ v ≠ 0 := by
  have he : ∃ χ : H →ₗ[K] K, (LieModule.weightSpace M χ).toSubmodule ≠ ⊥ := by
    by_contra! hn
    have ht := LieSubmodule.iSup_toSubmodule_eq_top.mpr h
    simp only [hn, iSup_bot] at ht
    exact bot_ne_top ht
  obtain ⟨χ, hχ⟩ := he
  obtain ⟨v, hv, hv0⟩ := (LieModule.weightSpace M χ).toSubmodule.ne_bot_iff.mp hχ
  exact ⟨χ, v, hv, hv0⟩

end BGG

namespace BGG
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

/-- Every nonzero object of O for a split semisimple Lie algebra contains a nonzero
highest-weight vector. The positive subalgebra and its generators come from the root base. -/
theorem IsInCategoryO.exists_highestWeightVector [Nontrivial M]
    (hO : IsInCategoryO K L H (nPos H Δ) M) :
    ∃ μ : H →ₗ[K] K, ∃ v : M, v ≠ 0 ∧
      HighestWeightQuotient.IsHighestWeight H (nPos H Δ) μ v := by
  classical
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  obtain ⟨_, hweight, hloc⟩ := hO
  obtain ⟨μ, v, hv, hv0⟩ := hweight.exists_nonzero_weightVector
  let b := generatorBasis H Δ
  let e : Δ.support → nPos H Δ := fun i =>
    ⟨b.e i, LieSubalgebra.subset_lieSpan (Set.mem_range_self i)⟩
  have he (i : Δ.support) (h : H) :
      ⁅(h : L), (e i : L)⁆ = (rootSystem H).root i h • (e i : L) := by
    simpa only [e, b, generatorBasis_baseSupp, LieSubalgebra.coe_bracket_of_module] using (b.baseSupp_apply_smul_e i h).symm
  obtain ⟨χ, x, hx0, hx, hkill⟩ :=
    exists_weight_vector_killed_by_positive_generators H (nPos H Δ)
      (fun h z => BGG.Lie.Triangular.cartan_lie_nPos b h.property z.property)
      (fun i : Δ.support => (rootSystem H).root i) Δ.linearIndepOn_root e he hloc μ v hv hv0
  refine ⟨χ, x, hx0, ?_, ?_⟩
  · intro z
    change ⁅(z : L), x⁆ = 0
    exact lie_eq_zero_of_mem_lieSpan_generators b.e x hkill z.property
  · intro h
    exact (LieModule.mem_weightSpace χ x).mp hx h

end BGG



