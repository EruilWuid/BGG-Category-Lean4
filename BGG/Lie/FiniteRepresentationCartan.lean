import BGG.Lie.FiniteRepresentationSl2
import BGG.Lie.FullRootBasis
import BGG.CategoryO.Predicates

/-! Ordinary Cartan weights in arbitrary finite-dimensional representations. -/
noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
namespace BGG.FiniteRepresentation
open LieAlgebra LieAlgebra.IsKilling LieModule BGG.Lie.RootTriangular
variable {K L M : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [Module.Finite K M]

lemma isSemisimple_coroot (α : H.root) :
    (toEnd K H M ((rootSystem H).coroot α)).IsSemisimple := by
  let T := fullRootTriple H α
  have hs := BGG.FiniteRepresentationSl2.isSemisimple_h (K := K) (M := M) T.property.1
  have he := T.property.1.h_eq_coroot (H.isNonZero_coe_root α)
    T.property.2.1 T.property.2.2
  change (toEnd K L M (coroot α.val : L)).IsSemisimple
  rw [← he]
  exact hs

/-- Every element of the Cartan acts semisimply on an arbitrary finite representation. -/
lemma isSemisimple_cartan (x : H) : (toEnd K H M x).IsSemisimple := by
  have hx : x ∈ Submodule.span K (Set.range (rootSystem H).coroot) := by
    rw [RootPairing.IsRootSystem.span_coroot_eq_top]
    trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨α,rfl⟩ := hy
    exact isSemisimple_coroot H α
  | zero => simpa only [map_zero] using (Module.End.isSemisimple_zero (R := K) (M := M))
  | add y z hy hz iy iz =>
    have hc : Commute (toEnd K H M y) (toEnd K H M z) := by
      rw [commute_iff_lie_eq, ← LieHom.map_lie, trivial_lie_zero, map_zero]
    simpa only [map_add] using iy.add_of_commute hc iz
  | smul a y hy iy =>
    simpa only [map_smul] using Module.End.IsSemisimple_smul a iy

/-- Ordinary, not merely generalized, Cartan weight spaces span every finite representation. -/
theorem weightSemisimple : BGG.WeightSemisimple K H M := by
  unfold BGG.WeightSemisimple
  apply top_unique
  rw [← LieModule.iSup_genWeightSpace_eq_top' K H M]
  apply iSup_le
  intro χ
  apply le_iSup_of_le (χ : H →ₗ[K] K)
  intro v hv
  rw [LieModule.mem_weightSpace]
  intro x
  have hx := LieModule.genWeightSpace_le_genWeightSpaceOf M x χ hv
  change v ∈ (toEnd K H M x).maxGenEigenspace (χ x) at hx
  rw [(isSemisimple_cartan H x).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    Module.End.mem_eigenspace_iff] at hx
  exact hx

end BGG.FiniteRepresentation

