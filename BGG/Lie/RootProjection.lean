import BGG.Lie.FullRootBasis
import BGG.Lie.RootBasis

/-! Cartan projection and the diagonal root bracket in full root coordinates. -/
noncomputable section
namespace BGG.Lie.RootTriangular
open LieAlgebra LieAlgebra.IsKilling LieModule Module
variable {K L I : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (bH : Module.Basis I K H)

/-- Projection along the sum of all nonzero root spaces. -/
def rootCartanProjection : L →ₗ[K] H :=
  (fullRootBasis H bH).constr K (Sum.elim bH (fun _ => 0))

@[simp] theorem rootCartanProjection_root (α : H.root) :
    rootCartanProjection H bH (fullRootVector H α) = 0 := by
  rw [← fullRootBasis_root H bH]
  exact (fullRootBasis H bH).constr_basis K _ (Sum.inr α)

@[simp] theorem rootCartanProjection_cartan (h : H) :
    rootCartanProjection H bH (h : L) = h := by
  have he : (rootCartanProjection H bH).comp H.toSubmodule.subtype = LinearMap.id := by
    apply bH.ext
    intro i
    change rootCartanProjection H bH (bH i : L) = bH i
    rw [← fullRootBasis_cartan H bH]
    exact (fullRootBasis H bH).constr_basis K _ (Sum.inl i)
  exact LinearMap.congr_fun he h

/-- Every nonzero root direction has zero Cartan projection, including brackets
whose weight is not known in advance to be a root. -/
theorem rootCartanProjection_eq_zero_of_rootSpace (χ : H → K) (hχ : χ ≠ 0)
    {x : L} (hx : x ∈ rootSpace H χ) : rootCartanProjection H bH x = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hb : rootSpace H χ ≠ ⊥ := by
    intro hb
    rw [hb] at hx
    exact hx0 hx
  let α : H.root := ⟨⟨χ,hb⟩, by simpa [Weight.IsNonZero, Weight.IsZero] using hχ⟩
  have he := toSubmodule_rootSpace_eq_span α.val (H.isNonZero_coe_root α) _
    (fullRootVector_ne_zero H α) (fullRootVector_mem H α)
  have hm : x ∈ (rootSpace H α.val).toSubmodule := hx
  rw [he, Submodule.mem_span_singleton] at hm
  obtain ⟨c,hc⟩ := hm
  rw [← hc, map_smul, rootCartanProjection_root, smul_zero]

/-- Off-diagonal brackets of opposite and ordinary root vectors have no Cartan part. -/
theorem rootCartanProjection_lie_ne (α β : H.root) (hαβ : α ≠ β) :
    rootCartanProjection H bH ⁅fullRootOpposite H α, fullRootVector H β⁆ = 0 := by
  apply rootCartanProjection_eq_zero_of_rootSpace H bH
    (-(α.val : H → K) + (β.val : H → K))
  · intro he
    apply hαβ
    apply Subtype.ext
    apply Weight.ext
    have hab : (β.val : H → K) = (α.val : H → K) := by
      simpa only [add_neg_cancel_left, add_zero] using
        congrArg (fun f : H → K => (α.val : H → K) + f) he
    exact congrFun hab.symm
  · exact lie_mem_genWeightSpace_of_mem_genWeightSpace
      (fullRootOpposite_mem H α) (fullRootVector_mem H β)

/-- On the matching root, the Cartan component is the negative coroot. -/
@[simp] theorem rootCartanProjection_lie_self (α : H.root) :
    rootCartanProjection H bH ⁅fullRootOpposite H α, fullRootVector H α⁆ = -coroot α.val := by
  rw [fullRootOpposite_lie, map_neg, rootCartanProjection_cartan]

theorem fullRootCoroot_ne_zero (α : H.root) : (coroot α.val : H) ≠ 0 := by
  intro hz
  apply (fullRootTriple H α).property.1.h_ne_zero
  rw [(fullRootTriple H α).property.1.h_eq_coroot (H.isNonZero_coe_root α)
    (fullRootVector_mem H α) (fullRootOpposite_mem H α)]
  exact congrArg Subtype.val hz

/-- The constant root-degree bracket matrix is diagonal with nonzero entries. -/
theorem rootCartanProjection_lie [DecidableEq H.root] (α β : H.root) :
    rootCartanProjection H bH ⁅fullRootOpposite H α, fullRootVector H β⁆ =
      if α = β then -coroot α.val else 0 := by
  classical
  by_cases he : α = β
  · subst β
    simp
  · rw [if_neg he, rootCartanProjection_lie_ne H bH α β he]

/-- The negative-root subalgebra has zero Cartan projection. -/
theorem rootCartanProjection_nNeg (Δ : (rootSystem H).Base) (x : nNeg H Δ) :
    rootCartanProjection H bH (x : L) = 0 := by
  have hle : (nNeg H Δ).toSubmodule ≤ LinearMap.ker (rootCartanProjection H bH) := by
    rw [nNeg_eq_rootSpace_sum]
    simp only [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun n => iSup_le fun hn => ?_
    intro y hy
    apply rootCartanProjection_eq_zero_of_rootSpace H bH
      (∑ i, n i • -(rootSystem H).root i) ?_ hy
    intro he
    apply negativeCombination_ne_zero H Δ hn
    apply LinearMap.ext
    intro h
    have hh := congrFun he h
    simpa [negativeCombination, Finset.sum_neg_distrib] using hh
  exact hle x.property

/-- The positive-root subalgebra has zero Cartan projection. -/
theorem rootCartanProjection_nPos (Δ : (rootSystem H).Base) (x : nPos H Δ) :
    rootCartanProjection H bH (x : L) = 0 := by
  have hle : (nPos H Δ).toSubmodule ≤ LinearMap.ker (rootCartanProjection H bH) := by
    rw [nPos_eq_rootSpace_sum]
    simp only [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun n => iSup_le fun hn => ?_
    intro y hy
    apply rootCartanProjection_eq_zero_of_rootSpace H bH
      (∑ i, n i • (rootSystem H).root i) ?_ hy
    intro he
    apply negativeCombination_ne_zero H Δ hn
    apply LinearMap.ext
    intro h
    have hh := congrFun he h
    simpa [negativeCombination] using congrArg (fun r : K => -r) hh
  exact hle x.property

end BGG.Lie.RootTriangular



