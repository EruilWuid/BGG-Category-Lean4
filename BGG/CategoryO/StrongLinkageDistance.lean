import BGG.CategoryO.VermaFiniteProjectiveDimension
import BGG.CategoryO.VermaSimpleHigherExtBounds

/-! A finite chain length for arbitrary weights at the end of §6.15.
Count strict changes of highest weight, allowing a final weak comparison. -/
set_option Elab.async false
noncomputable section
namespace BGG.StrongLinkageDistance
open Verma VermaFiniteProjectiveDimension
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
attribute [local instance] VermaHigherExtBounds.linkage_noetherian
  VermaHigherExtBounds.linkage_enoughProjectives VermaHigherExtBounds.linkage_hasExt
local notation "V" => NativeVermaExtensions.vermaObj H Δ
local notation "S" => NativeVermaExtensions.simpleObj H Δ
local notation "O" => CategoryO K L H (nPos H Δ)


def hasChain : ℕ → (H →ₗ[K] K) → (H →ₗ[K] K) → Prop
  | 0, μ, ν => StrongLinkage H Δ μ ν
  | n+1, μ, ν => ∃ η, StrongLinkage H Δ μ η ∧ η ≠ μ ∧ hasChain n η ν

omit [IsAlgClosed K] in
theorem linked {n : ℕ} {μ ν : Wt} (h : hasChain H Δ n μ ν) : StrongLinkage H Δ μ ν := by
  induction n generalizing μ with
  | zero => exact h
  | succ n ih =>
    obtain ⟨η,hη,_,ht⟩ := h
    exact strongLinkage_trans H Δ hη (ih ht)

theorem chain_bound {n : ℕ} {μ ν : Wt} (h : hasChain H Δ n μ ν) :
    (upperFiber H Δ ν).ncard + n ≤ (upperFiber H Δ μ).ncard := by
  induction n generalizing μ with
  | zero =>
    by_cases he : ν = μ
    · rw [he,add_zero]
    · exact le_of_lt (upperFiber_strict H Δ h he)
  | succ n ih =>
    obtain ⟨η,hη,hne,ht⟩ := h
    have hh := ih ht
    have hl := upperFiber_strict H Δ hη hne
    omega

def distance (μ ν : Wt) : ℕ := sSup {n | hasChain H Δ n μ ν}

theorem chain_le_distance {n : ℕ} {μ ν : Wt} (h : hasChain H Δ n μ ν) :
    n ≤ distance H Δ μ ν := by
  apply le_csSup (s := {n | hasChain H Δ n μ ν}) _ h
  refine ⟨(upperFiber H Δ μ).ncard,?_⟩
  intro k hk
  exact le_trans (Nat.le_add_left _ _) (chain_bound H Δ hk)

theorem distance_attained {μ ν : Wt} (h : StrongLinkage H Δ μ ν) :
    hasChain H Δ (distance H Δ μ ν) μ ν := by
  have hne : {n | hasChain H Δ n μ ν}.Nonempty := ⟨0,h⟩
  have hb : BddAbove {n | hasChain H Δ n μ ν} := by
    refine ⟨(upperFiber H Δ μ).ncard,?_⟩
    intro k hk
    exact le_trans (Nat.le_add_left _ _) (chain_bound H Δ hk)
  exact Nat.sSup_mem hne hb

theorem distance_self (μ : Wt) : distance H Δ μ μ = 0 := by
  have h := chain_bound H Δ (distance_attained H Δ (strongLinkage_refl H Δ μ))
  omega

omit [IsAlgClosed K] in
theorem distance_zero_of_unlinked {μ ν : Wt} (h : ¬ StrongLinkage H Δ μ ν) :
    distance H Δ μ ν = 0 := by
  have he : {n | hasChain H Δ n μ ν} = ∅ := by
    exact Set.eq_empty_of_forall_notMem fun _ hn => h (linked H Δ hn)
  rw [distance,he,csSup_empty]; rfl

theorem distance_positive_iff (μ ν : Wt) :
    0 < distance H Δ μ ν ↔ StrongLinkage H Δ μ ν ∧ μ ≠ ν := by
  constructor
  · intro hp
    refine ⟨Classical.byContradiction fun h => hp.ne' (distance_zero_of_unlinked H Δ h),?_⟩
    rintro rfl
    exact hp.ne' (distance_self H Δ μ)
  · rintro ⟨h,hne⟩
    exact chain_le_distance (n:=1) H Δ ⟨ν,h,hne.symm,strongLinkage_refl H Δ ν⟩

end BGG.StrongLinkageDistance
