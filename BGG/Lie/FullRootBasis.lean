import BGG.Lie.RootTriangular
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! A basis of the Cartan together with all root directions. -/
noncomputable section
namespace BGG.Lie.RootTriangular
open LieAlgebra LieAlgebra.IsKilling LieModule Module
variable {K L I : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L]

/-- A root sl2 triple, chosen independently for each root. -/
def fullRootTriple (α : H.root) : {t : L × L × L //
    IsSl2Triple t.1 t.2.1 t.2.2 ∧
      t.2.1 ∈ rootSpace H α.val ∧ t.2.2 ∈ rootSpace H (-α.val)} := by
  apply Classical.choice
  obtain ⟨h,e,f,ht,he,hf⟩ := exists_isSl2Triple_of_weight_isNonZero (H.isNonZero_coe_root α)
  exact ⟨⟨(h,e,f), ht, he, hf⟩⟩

def fullRootVector (α : H.root) : L := (fullRootTriple H α).val.2.1
def fullRootOpposite (α : H.root) : L := (fullRootTriple H α).val.2.2

theorem fullRootVector_mem (α : H.root) : fullRootVector H α ∈ rootSpace H α.val :=
  (fullRootTriple H α).property.2.1

theorem fullRootOpposite_mem (α : H.root) : fullRootOpposite H α ∈ rootSpace H (-α.val) :=
  (fullRootTriple H α).property.2.2

theorem fullRootVector_ne_zero (α : H.root) : fullRootVector H α ≠ 0 :=
  (fullRootTriple H α).property.1.e_ne_zero

theorem fullRootOpposite_lie (α : H.root) :
    ⁅fullRootOpposite H α, fullRootVector H α⁆ = -(coroot α.val : L) := by
  rw [← lie_skew]
  congr 1
  exact (fullRootTriple H α).property.1.lie_e_f.trans
    ((fullRootTriple H α).property.1.h_eq_coroot (H.isNonZero_coe_root α)
      (fullRootVector_mem H α) (fullRootOpposite_mem H α))

/-- The sum of all nonzero root spaces. -/
def fullRootSpan : Submodule K L := ⨆ α : H.root, (rootSpace H α.val).toSubmodule

theorem fullRootVector_linearIndependent : LinearIndependent K (fullRootVector H) := by
  have hi := (LieModule.iSupIndep_genWeightSpace K H L).comp
    (f := fun α : H.root => (α.val : H → K)) (by
      intro α β h
      exact Subtype.ext (Weight.ext (congrFun h)))
  exact iSupIndep.linearIndependent _ (LieSubmodule.iSupIndep_toSubmodule.mpr hi)
    (fullRootVector_mem H) (fullRootVector_ne_zero H)

theorem span_fullRootVector : Submodule.span K (Set.range (fullRootVector H)) = fullRootSpan H := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨α, rfl⟩
    exact (le_iSup (fun α : H.root => (rootSpace H α.val).toSubmodule) α) (fullRootVector_mem H α)
  · apply iSup_le
    intro α
    rw [toSubmodule_rootSpace_eq_span α.val (H.isNonZero_coe_root α) _
      (fullRootVector_ne_zero H α) (fullRootVector_mem H α)]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self α))

theorem cartan_disjoint_fullRootSpan : Disjoint H.toSubmodule (fullRootSpan H) := by
  have hi := LieSubmodule.iSupIndep_toSubmodule.mpr (LieModule.iSupIndep_genWeightSpace K H L)
  have hd := hi (0 : H → K)
  have he : (rootSpace H (0 : H → K)).toSubmodule = H.toSubmodule := by
    rw [rootSpace_zero_eq]
    rfl
  change Disjoint (rootSpace H (0 : H → K)).toSubmodule
    (⨆ χ : H → K, ⨆ (_ : χ ≠ 0), (rootSpace H χ).toSubmodule) at hd
  rw [he] at hd
  apply hd.mono_right
  apply iSup_le
  intro α
  exact le_iSup_of_le (α.val : H → K) (le_iSup_of_le (H.isNonZero_coe_root α) le_rfl)

theorem cartan_sup_fullRootSpan : H.toSubmodule ⊔ fullRootSpan H = ⊤ := by
  apply top_unique
  have he : (⨆ χ : H → K, (rootSpace H χ).toSubmodule) = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top]
    rfl
  rw [← he]
  apply iSup_le
  intro χ
  by_cases hz : χ = 0
  · subst χ
    rw [rootSpace_zero_eq]
    exact le_sup_left
  by_cases hb : rootSpace H χ = ⊥
  · simp [hb]
  let α : H.root := ⟨⟨χ,hb⟩, by simpa [Weight.IsNonZero, Weight.IsZero] using hz⟩
  exact (le_iSup (fun α : H.root => (rootSpace H α.val).toSubmodule) α).trans le_sup_right

variable (bH : Module.Basis I K H)

def fullRootFamily : I ⊕ H.root → L := Sum.elim (fun i => (bH i : L)) (fullRootVector H)

theorem span_fullCartanBasis :
    Submodule.span K (Set.range (fun i => (bH i : L))) = H.toSubmodule := by
  have he := congrArg (Submodule.map H.toSubmodule.subtype) bH.span_eq
  simpa only [Submodule.map_span, ← Set.range_comp, Function.comp_def,
    Submodule.map_top, Submodule.range_subtype, Submodule.subtype_apply] using he

theorem fullRootFamily_linearIndependent : LinearIndependent K (fullRootFamily H bH) := by
  apply (bH.linearIndependent.map' H.toSubmodule.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).sum_type
    (fullRootVector_linearIndependent H)
  change Disjoint (Submodule.span K (Set.range (fun i => (bH i : L))))
    (Submodule.span K (Set.range (fullRootVector H)))
  rw [span_fullCartanBasis, span_fullRootVector]
  exact cartan_disjoint_fullRootSpan H

theorem span_fullRootFamily : Submodule.span K (Set.range (fullRootFamily H bH)) = ⊤ := by
  rw [fullRootFamily, Set.Sum.elim_range, Submodule.span_union, span_fullCartanBasis,
    span_fullRootVector, cartan_sup_fullRootSpan]

def fullRootBasis : Module.Basis (I ⊕ H.root) K L :=
  Module.Basis.mk (fullRootFamily_linearIndependent H bH) (span_fullRootFamily H bH).ge

@[simp] theorem fullRootBasis_cartan (i : I) : fullRootBasis H bH (Sum.inl i) = (bH i : L) :=
  Module.Basis.mk_apply _ _ _

@[simp] theorem fullRootBasis_root (α : H.root) : fullRootBasis H bH (Sum.inr α) = fullRootVector H α :=
  Module.Basis.mk_apply _ _ _

end BGG.Lie.RootTriangular


