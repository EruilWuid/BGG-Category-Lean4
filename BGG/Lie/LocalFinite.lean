import BGG.Lie.Line
import BGG.CategoryO.Predicates

namespace BGG
variable {k g M : Type*} [Field k] [LieRing g] [LieAlgebra k g]
  [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]

/-- A locally nilpotent generator acts locally finitely through its one-dimensional Lie algebra. -/
theorem locallyFinite_lieLine_of_locallyNilpotent (x : g)
    (hnil : ∀ q : M, ∃ n : ℕ, (LieModule.toEnd k g M x ^ n) q = 0) :
    LocallyFinite k (lieLine (k := k) x) M := by
  intro q
  obtain ⟨n, hn⟩ := hnil q
  let E := LieModule.toEnd k g M x
  let T : Submodule k M := Submodule.span k (Set.range (fun i : Fin (n+1) => (E ^ i.val) q))
  have hmem (i : Fin (n+1)) : (E ^ i.val) q ∈ T := Submodule.subset_span ⟨i, rfl⟩
  have hT : Module.Finite k T := Module.Finite.span_of_finite k (Set.finite_range _)
  have hEq (i : Fin (n+1)) : E ((E ^ i.val) q) ∈ T := by
    by_cases hi : i.val + 1 < n+1
    · simpa only [pow_succ', Module.End.mul_apply] using hmem ⟨i.val+1, hi⟩
    · have he : i.val = n := by omega
      have hz : E ((E ^ i.val) q) = 0 := by rw [he, hn, map_zero]
      rw [hz]
      exact T.zero_mem
  have hE (w : M) (hw : w ∈ T) : E w ∈ T := by
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨i, rfl⟩ := hw; exact hEq i
    | zero => simpa using T.zero_mem
    | add a b _ _ ha hb => simpa only [map_add] using T.add_mem ha hb
    | smul c a _ ha => simpa only [map_smul] using T.smul_mem c ha
  let S : LieSubmodule k (lieLine (k := k) x) M :=
    { T with
      lie_mem := by
        intro y w hw
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp y.property
        change ⁅(y : g), w⁆ ∈ T
        rw [← hc, smul_lie]
        exact T.smul_mem c (hE w hw) }
  have hq : q ∈ S := by
    change q ∈ T
    simpa only [pow_zero, Module.End.one_apply] using hmem ⟨0, Nat.zero_lt_succ n⟩
  have hle : LieSubmodule.lieSpan k (lieLine (k := k) x) ({q} : Set M) ≤ S := by
    rw [LieSubmodule.lieSpan_le]
    simpa using hq
  exact Submodule.finiteDimensional_of_le (show
    (LieSubmodule.lieSpan k (lieLine (k := k) x) ({q} : Set M)).toSubmodule ≤ T from hle)

end BGG

