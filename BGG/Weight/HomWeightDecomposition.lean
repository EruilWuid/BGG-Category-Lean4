import BGG.CategoryO.WeightExact

/-! Weight decomposition of linear maps from a module with a finite weight basis. -/

noncomputable section

namespace BGG.WeightHom

open Module
open scoped Classical BigOperators

variable {K H A N I : Type*} [Field K] [LieRing H] [LieAlgebra K H] [LieRing.IsNilpotent H]
  [AddCommGroup A] [Module K A] [LieRingModule H A] [LieModule K H A]
  [AddCommGroup N] [Module K N] [LieRingModule H N] [LieModule K H N]
  (b : Basis I K A) (χ : I → H →ₗ[K] K)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Insert a vector as the value of a map on one basis vector and zero on the others. -/
def basisComponent (i : I) : N →ₗ[K] (A →ₗ[K] N) where
  toFun v := (b.coord i).smulRight v
  map_add' v w := by
    apply LinearMap.ext
    intro a
    change (b.coord i a) • (v + w) = (b.coord i a) • v + (b.coord i a) • w
    exact smul_add _ _ _
  map_smul' r v := by
    apply LinearMap.ext
    intro a
    change (b.coord i a) • (r • v) = r • ((b.coord i a) • v)
    exact smul_comm (b.coord i a) r v

theorem basisComponent_at_basis (i j : I) (v : N) :
    basisComponent b i v (b j) = if i=j then v else 0 := by
  by_cases h : i=j
  · subst j
    simp [basisComponent]
  · simp [basisComponent,h,Ne.symm h]

/-- The rank-one component shifts the target vector's weight by the negative source basis weight. -/
theorem basisComponent_weight (hb : ∀ i, b i ∈ LieModule.weightSpace A (χ i))
    (i : I) (η : H →ₗ[K] K) (v : LieModule.weightSpace N η) :
    basisComponent b i v.val ∈ LieModule.weightSpace (A →ₗ[K] N) (η-χ i) := by
  rw [LieModule.mem_weightSpace]
  intro h
  apply b.ext
  intro j
  rw [LieHom.lie_apply,(LieModule.mem_weightSpace (χ j) (b j)).mp (hb j) h,map_smul,
    LinearMap.smul_apply,basisComponent_at_basis]
  by_cases he : i=j
  · subst j
    rw [if_pos rfl,(LieModule.mem_weightSpace η v.val).mp v.property h,LinearMap.sub_apply,sub_smul]
  · rw [if_neg he,lie_zero,smul_zero,smul_zero,sub_zero]

/-- Hom from a finite weight basis into a weight module has its ordinary Cartan weight decomposition. -/
theorem weightSemisimple [Fintype I] (hb : ∀ i, b i ∈ LieModule.weightSpace A (χ i))
    (hN : WeightSemisimple K H N) : WeightSemisimple K H (A →ₗ[K] N) := by
  apply LieSubmodule.iSup_toSubmodule_eq_top.mp
  let S := ⨆ η : H →ₗ[K] K, (LieModule.weightSpace (A →ₗ[K] N) η).toSubmodule
  change S = ⊤
  apply top_unique
  intro f _
  have hi (i : I) : basisComponent b i (f (b i)) ∈ S := by
    have hle : (⨆ η : H →ₗ[K] K, (LieModule.weightSpace N η).toSubmodule).map (basisComponent b i) ≤ S := by
      rw [Submodule.map_iSup]
      apply iSup_le
      intro η
      rintro _ ⟨v,hv,rfl⟩
      exact Submodule.mem_iSup_of_mem (η-χ i) (basisComponent_weight b χ hb i η ⟨v,hv⟩)
    rw [LieSubmodule.iSup_toSubmodule_eq_top.mpr hN,Submodule.map_top] at hle
    exact hle ⟨f (b i),rfl⟩
  have he : ∑ i : I, basisComponent b i (f (b i)) = f := by
    apply b.ext
    intro j
    simp [LinearMap.sum_apply,basisComponent_at_basis]
  rw [← he]
  exact S.sum_mem (fun i _ => hi i)

end BGG.WeightHom