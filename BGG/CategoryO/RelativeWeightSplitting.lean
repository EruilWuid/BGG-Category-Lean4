import BGG.CategoryO.WeightExact
import BGG.Weight.RestrictedDualRealization

/-! A surjection from a Cartan weight module splits as a map of Cartan modules. -/

noncomputable section

namespace BGG

open scoped DirectSum Classical

variable {K H M N : Type*} [Field K] [LieRing H] [LieAlgebra K H] [LieRing.IsNilpotent H]
  [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]
  [AddCommGroup N] [Module K N] [LieRingModule H N] [LieModule K H N]

set_option maxHeartbeats 2400000

private theorem linearMap_ext_on_weights {P : Type*} [AddCommGroup P] [Module K P]
    (hN : WeightSemisimple K H N) (a b : N →ₗ[K] P)
    (h : ∀ χ : H →ₗ[K] K, ∀ v : LieModule.weightSpace N χ, a v = b v) : a = b := by
  apply sub_eq_zero.mp
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr hN]
  apply iSup_le
  intro χ v hv
  exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h χ ⟨v,hv⟩))

/-- A surjection between actual weight modules has a linear Cartan-equivariant section.
Choose a section on each weight space and use the internal weight decomposition. -/
theorem exists_cartan_section (hM : WeightSemisimple K H M) (hN : WeightSemisimple K H N)
    (f : M →ₗ⁅K,H⁆ N) (hf : Function.Surjective f) :
    ∃ s : N →ₗ⁅K,H⁆ M, Function.RightInverse s f := by
  classical
  let I := H →ₗ[K] K
  let A (χ : I) := LieModule.weightSpace M χ
  let B (χ : I) := LieModule.weightSpace N χ
  have hsec (χ : I) : ∃ s : B χ →ₗ[K] A χ, (weightSpaceMap f χ).comp s = LinearMap.id :=
    (weightSpaceMap f χ).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (weightSpaceMap_surjective hM f hf χ))
  choose t ht using hsec
  let j : (⨁ χ : I, B χ) →ₗ[K] M := DirectSum.toModule K I M
    (fun χ => ((A χ).toSubmodule.subtype).comp (t χ))
  let e := weightDecompositionEquiv hN
  let s := j.comp e.toLinearMap
  have s_weight (χ : I) (v : B χ) : s v = (t χ v).val := by
    have he : e v = DirectSum.lof K I (fun χ => ↥(B χ)) χ v := by
      apply e.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      change (v : N) = DirectSum.coeLinearMap (fun ψ : I => (B ψ).toSubmodule)
        (DirectSum.lof K I (fun ψ => ↥(B ψ)) χ v)
      exact (DirectSum.coeLinearMap_lof (fun ψ : I => (B ψ).toSubmodule) χ v).symm
    change j (e v) = _
    rw [he]
    exact DirectSum.toModule_lof K
      (φ := fun ψ : I => ((A ψ).toSubmodule.subtype).comp (t ψ)) χ v
  have hLie (h : H) : s.comp (LieModule.toEnd K H N h) = (LieModule.toEnd K H M h).comp s := by
    apply linearMap_ext_on_weights hN
    intro χ v
    change s ⁅h,(v:N)⁆ = ⁅h,s (v:N)⁆
    have hv := (LieModule.mem_weightSpace χ (v:N)).mp v.property h
    have ht' := (LieModule.mem_weightSpace χ (t χ v).val).mp (t χ v).property h
    rw [hv,map_smul,s_weight,ht']
  refine ⟨{ s with map_lie' := fun {h v} => LinearMap.congr_fun (hLie h) v },?_⟩
  have hId : f.toLinearMap.comp s = LinearMap.id := by
    apply linearMap_ext_on_weights hN
    intro χ v
    change f (s v) = (v:N)
    rw [s_weight]
    exact congrArg (fun w : B χ => w.val) (LinearMap.congr_fun (ht χ) v)
  intro v
  exact LinearMap.congr_fun hId v

end BGG
