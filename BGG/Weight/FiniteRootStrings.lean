import BGG.Weight.RootCoset
import BGG.Weight.FiniteReflection
import BGG.Weight.RestrictedDualStable

/-! A finite-dimensional module has no gap on a root string. The
argument works over the original splitting field. -/
set_option Elab.async false
noncomputable section
namespace BGG.FiniteRootStrings
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L]
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open LieModule
local notation "Φ" => rootSystem H
variable {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [Module.Finite K M]



theorem at_least_one_step (a : H.root) (μ ν : Wt) (n : ℕ) (hn : 0 < n)
    (he : ν = μ + (n:K) • (Φ).root a) (hμ : weightCharacter (M:=M) μ ≠ 0) (hν : weightCharacter (M:=M) ν ≠ 0) :
    weightCharacter (M:=M) (μ + (Φ).root a) ≠ 0 ∨ weightCharacter (M:=M) (ν - (Φ).root a) ≠ 0 := by
  obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank K (weightSpace M μ) from Nat.pos_of_ne_zero hμ)
  obtain ⟨y,hy⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank K (weightSpace M ν) from Nat.pos_of_ne_zero hν)
  by_cases hr : ⁅fullRootVector H a,x.val⁆ = 0
  · by_cases hl : ⁅fullRootOpposite H a,y.val⁆ = 0
    · let t := (fullRootTriple H a).property.1
      let h := (Φ).coroot a
      have ht : (fullRootTriple H a).val.1 = (h:L) := t.h_eq_coroot (H.isNonZero_coe_root a)
        (fullRootVector_mem H a) (fullRootOpposite_mem H a)
      have hp : t.HasPrimitiveVectorWith x.val (μ h) := by
        refine ⟨fun e => hx (Subtype.ext e),?_,hr⟩
        rw [ht]
        exact (mem_weightSpace _ _).mp x.property h
      have hq : t.symm.HasPrimitiveVectorWith y.val (-ν h) := by
        refine ⟨fun e => hy (Subtype.ext e),?_,hl⟩
        rw [neg_lie,neg_smul,ht]
        exact congrArg Neg.neg ((mem_weightSpace _ _).mp y.property h)
      obtain ⟨i,hi⟩ := hp.exists_nat
      obtain ⟨j,hj⟩ := hq.exists_nat
      have h2 : (Φ).root a h = (2:K) := (Φ).root_coroot_two a
      rw [he,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hi,h2] at hj
      have hz : ((i+n*2+j:ℕ):K) = 0 := by
        push_cast
        rw [← hj,add_neg_cancel]
      have h' := Nat.cast_injective (R:=K) (hz.trans Nat.cast_zero.symm)
      omega
    · right
      have hm : ⁅fullRootOpposite H a,y.val⁆ ∈ weightSpace M (ν - (Φ).root a) := by
        rw [sub_eq_add_neg,add_comm]
        refine lie_mem_weightSpace_add H _ _ ?_ y.property
        refine (mem_weightSpace _ _).mpr fun h => ?_
        exact lie_eq_smul_of_mem_rootSpace (fullRootOpposite_mem H a) h
      exact Nat.ne_of_gt (Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨_,hm⟩,fun e => hl (congrArg Subtype.val e)⟩)
  · left
    have hm := fullRootVector_lie_weightSpace H a μ x.property
    exact Nat.ne_of_gt (Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨_,hm⟩,fun e => hr (congrArg Subtype.val e)⟩)

theorem intermediate (a : H.root) (μ : Wt) (n : ℕ) (hμ : weightCharacter (M:=M) μ ≠ 0)
    (hν : weightCharacter (M:=M) (μ + (n:K) • (Φ).root a) ≠ 0) (i : ℕ) (hi : i ≤ n) :
    weightCharacter (M:=M) (μ + (i:K) • (Φ).root a) ≠ 0 := by
  induction n generalizing μ i with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact hν
  | succ n ih =>
    obtain hl|hr := at_least_one_step (M:=M) H a μ _ (n+1) (Nat.succ_pos _) rfl hμ hν
    · cases i with
      | zero => simpa using hμ
      | succ j =>
        have ht (k : ℕ) : μ + ((k+1:ℕ):K) • (Φ).root a =
            μ + (Φ).root a + (k:K) • (Φ).root a := by rw [Nat.cast_succ,add_smul,one_smul];abel
        rw [ht] at hν ⊢
        exact ih _ hl hν j (Nat.le_of_succ_le_succ hi)
    · by_cases he : i = n+1
      · rwa [he]
      · have ht : μ + ((n+1:ℕ):K) • (Φ).root a - (Φ).root a =
            μ + (n:K) • (Φ).root a := by rw [Nat.cast_succ,add_smul,one_smul];abel
        rw [ht] at hr
        exact ih _ hμ hr _ (by omega)

theorem intermediate_integer (a : H.root) (μ : Wt) (k i : ℤ)
    (hμ : weightCharacter (M:=M) μ ≠ 0)
    (hν : weightCharacter (M:=M) (μ + (k:K) • (Φ).root a) ≠ 0)
    (hi : (0 ≤ i ∧ i ≤ k) ∨ (k ≤ i ∧ i ≤ 0)) :
    weightCharacter (M:=M) (μ + (i:K) • (Φ).root a) ≠ 0 := by
  rcases hi with h|h
  · have hk : (k.toNat:K) = (k:K) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k)
    have he : (i.toNat:K) = (i:K) := by exact_mod_cast Int.toNat_of_nonneg h.1
    rw [← he]
    exact intermediate H a μ k.toNat hμ (by rw [hk];exact hν) _ (by omega)
  · let ν := μ + (k:K) • (Φ).root a
    have ht (j : ℤ) (hj : k ≤ j) : ν + ((j-k).toNat:K) • (Φ).root a =
        μ + (j:K) • (Φ).root a := by
      have hc : ((j-k).toNat:K) = ((j-k:ℤ):K) := by exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hj)
      rw [hc,Int.cast_sub]
      dsimp only [ν]
      module
    rw [← ht i h.1]
    apply intermediate H a ν (0-k).toNat hν _ _ (by omega)
    rw [ht 0 (by omega),Int.cast_zero,zero_smul,add_zero]
    exact hμ

end BGG.FiniteRootStrings
