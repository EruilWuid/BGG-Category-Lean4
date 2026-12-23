import BGG.Enveloping.PBW.Blocks

/-! PBW coordinates for quotienting by right multiplication by the last generator. -/

noncomputable section

namespace BGG.PBW

open Module

universe u

variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L]
  {n : ℕ} (b : Basis (Fin n) K L) (j : Fin n) (hj : ∀ i : Fin n, i≤j)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "B" => orderedMonomialBasis b

/-- Appending the final index preserves ordered words. -/
def appendLast (w : OrderedWord n) : OrderedWord n :=
  ⟨w.val++[j],by
    rw [List.sortedLE_append]
    exact ⟨w.property,List.sortedLE_iff_pairwise.mpr (by simp),fun i _ k hk => by simpa only [List.mem_singleton.mp hk] using hj i⟩⟩

theorem basis_appendLast (w : OrderedWord n) :
    B (appendLast j hj w) = B w * UniversalEnvelopingAlgebra.ι K (b j) := by
  simp [appendLast,word_append,word_cons]

include hj in
/-- Every PBW coordinate whose index omits the last generator kills the image
of right multiplication by that generator. -/
theorem repr_mul_last_eq_zero (w : OrderedWord n) (hw : j ∉ w.val) (x : U) :
    (B).repr (x * UniversalEnvelopingAlgebra.ι K (b j)) w = 0 := by
  let l : U →ₗ[K] K :=
    ((Finsupp.lapply w).comp (B).repr.toLinearMap).comp
      ((LinearMap.mul K U).flip (UniversalEnvelopingAlgebra.ι K (b j)))
  have h : l = 0 := by
    apply (B).ext
    intro v
    change (B).repr (B v * UniversalEnvelopingAlgebra.ι K (b j)) w = 0
    rw [← basis_appendLast b j hj,Basis.repr_self]
    have hne : appendLast j hj v ≠ w := by
      intro hv
      apply hw
      rw [← hv]
      simp [appendLast]
    simp [Finsupp.single_apply,hne]
  exact LinearMap.congr_fun h x

end BGG.PBW