import BGG.Weight.RationalWeylChambers
import Mathlib.Algebra.Module.Submodule.Union

/-! A nonidentity Weyl element fixing a rational subspace
must fix it inside some root hyperplane. -/

noncomputable section

namespace BGG.Weight.RationalWeylChambers

open Module BGG.RootWords RationalWeylStabilizer

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N)
  [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic] (B : P.Base)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option Elab.async false

/-- A rational point avoiding every root hyperplane has trivial
stabilizer in the actual Weyl group. -/
theorem weyl_eq_one_of_fixes_regular (B : P.Base)
    (x : M) (hx : ∀ a : ι, P.coroot' a x ≠ 0)
    (w : P.weylGroup) (hw : w • x = x) : w = 1 := by
  obtain ⟨v,hv⟩ := exists_closed P B x
  let g := v*w*v⁻¹
  have hg : g • (v • x) = v • x := by
    change (v*w*v⁻¹) • (v • x) = v • x
    rw [mul_smul,inv_smul_smul,mul_smul,hw]
  have hm := (fixes_iff_mem_wall_subgroup P B (v • x) hv g).mp hg
  have he : wallReflections P B (v • x) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a
    rintro ⟨k,rfl⟩
    have hk := k.property
    rw [coroot_smul P v x k.val] at hk
    exact hx _ hk
  rw [he,Subgroup.closure_empty] at hm
  have h₁ : g = 1 := hm
  calc
    w = v⁻¹*g*v := by dsimp [g]; group
    _ = 1 := by rw [h₁,mul_one,inv_mul_cancel]

/-- The linear fixed subspace of a Weyl element. -/
def rationalWeylFixedSubmodule (w : P.weylGroup) : Submodule ℚ M :=
  (w.val.weightEquiv.toLinearMap - LinearMap.id).ker

/-- The fixed subspace of a nonidentity element is contained in a
root hyperplane. -/
theorem rationalWeylFixedSubmodule_le_coroot_ker_of_ne_one (B : P.Base)
    (w : P.weylGroup) (hw : w ≠ 1) :
    ∃ a : ι, rationalWeylFixedSubmodule P w ≤ (P.coroot' a).ker := by
  let V := rationalWeylFixedSubmodule P w
  by_contra! h
  let H (a : ι) : Submodule ℚ V := (P.coroot' a).ker.comap V.subtype
  have hproper (a : ι) : H a ≠ ⊤ := by
    intro hTop
    apply h a
    intro x hx
    have hm : (⟨x,hx⟩ : V) ∈ H a := hTop ▸ Submodule.mem_top
    exact hm
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top H hproper
  have hreg (a : ι) : P.coroot' a x.val ≠ 0 := fun h₀ => hx a h₀
  have hfix : w • x.val = x.val := sub_eq_zero.mp x.property
  exact hw (weyl_eq_one_of_fixes_regular P B x.val hreg w hfix)

end BGG.Weight.RationalWeylChambers
