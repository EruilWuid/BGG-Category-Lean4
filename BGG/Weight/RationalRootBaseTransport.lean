import BGG.Weight.RationalRootRestriction
import Mathlib.LinearAlgebra.RootSystem.Base

/-! Scalar restriction retains the actual simple-root indices and positive system. -/
noncomputable section
namespace BGG.Weight.RationalRootBaseTransport
open Set Function

private theorem mem_closure_of_image {A B : Type*} [AddMonoid A] [AddMonoid B]
    (f : A →+ B) (hf : Injective f) (S : Set A) {a : A}
    (ha : f a ∈ AddSubmonoid.closure (f '' S)) : a ∈ AddSubmonoid.closure S := by
  rw [← AddMonoidHom.map_mclosure] at ha
  obtain ⟨b,hb,he⟩ := ha
  rcases hf he with rfl
  exact hb

variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [Module ℚ M] [IsScalarTower ℚ K M]
  [AddCommGroup N] [Module K N] [Module ℚ N] [IsScalarTower ℚ K N]
  (P : RootPairing ι K M N) [P.IsBalanced] [P.IsCrystallographic]
  (B : P.Base)
local instance valued : P.IsValuedIn ℚ := RootPairing.IsValuedIn.trans P ℚ ℤ
local notation "PQ" => P.restrictScalars ℚ

/-- The genuine rational root pairing inherits the same set of simple indices. -/
def base : (PQ).Base where
  support := B.support
  linearIndepOn_root := by
    apply LinearIndependent.of_comp (P.rootSpan ℚ).subtype
    exact LinearIndependent.restrict_scalars' ℚ B.linearIndepOn_root
  linearIndepOn_coroot := by
    apply LinearIndependent.of_comp (P.corootSpan ℚ).subtype
    exact LinearIndependent.restrict_scalars' ℚ B.linearIndepOn_coroot
  root_mem_or_neg_mem i := by
    let inc := (P.rootSpan ℚ).subtype.toAddMonoidHom
    have hS : inc '' ((PQ).root '' (B.support : Set ι)) = P.root '' (B.support : Set ι) := by
      rw [Set.image_image] <;> rfl
    rcases B.root_mem_or_neg_mem i with h | h
    · left
      exact mem_closure_of_image inc Subtype.val_injective _ (by rwa [hS])
    · right
      exact mem_closure_of_image inc Subtype.val_injective _ (by rwa [hS])
  coroot_mem_or_neg_mem i := by
    let inc := (P.corootSpan ℚ).subtype.toAddMonoidHom
    have hS : inc '' ((PQ).coroot '' (B.support : Set ι)) = P.coroot '' (B.support : Set ι) := by
      rw [Set.image_image] <;> rfl
    rcases B.coroot_mem_or_neg_mem i with h | h
    · left
      exact mem_closure_of_image inc Subtype.val_injective _ (by rwa [hS])
    · right
      exact mem_closure_of_image inc Subtype.val_injective _ (by rwa [hS])

theorem height_eq (i : ι) : (base P B).height i = B.height i := by
  obtain ⟨f,_,_,hf⟩ := B.exists_root_eq_sum_int i
  have hq : (PQ).root i = ∑ j ∈ (base P B).support, f j • (PQ).root j := by
    apply Subtype.ext
    let inc := (P.rootSpan ℚ).subtype.toAddMonoidHom
    change P.root i = inc (∑ j ∈ B.support, f j • (PQ).root j)
    rw [map_sum]
    simp_rw [map_zsmul]
    exact hf
  rw [(base P B).height_eq_sum hq, B.height_eq_sum hf] <;> rfl

theorem isPos_iff (i : ι) : (base P B).IsPos i ↔ B.IsPos i := by
  change (0 < (base P B).height i) ↔ 0 < B.height i
  rw [height_eq]

end BGG.Weight.RationalRootBaseTransport
