import BGG.CategoryO.BGGTermExtDegree

/-! Moving along the actual syzygies of the BGG resolution with a fixed
dominant simple target. The transition at the diagonal uses the vanishing
below the diagonal for the next syzygy. -/
set_option Elab.async false
noncomputable section
namespace BGG.BGGGlobalDimension
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits LieAlgebra.IsKilling Module
open Verma Verma.BGGSyzygies Verma.WeakBGGRegularSplitting Verma.WeakBGGCanonicalBiproduct
open scoped ModuleCat.Algebra Classical
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
attribute [local instance] VermaHigherExtBounds.linkage_enoughProjectives
  VermaHigherExtBounds.linkage_hasExt HasFiniteBiproducts.of_hasFiniteProducts
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "m" => RootWords.length (rootSystem H) Δ w₀
local notation "Y" => NativeVermaExtensions.simpleObj H Δ lam
local notation "T" => termObj H Δ lam hlam
local notation "Z" => cycleObj H Δ lam hlam
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false


theorem cycle_ext_below (j k : ℕ) (h : k < j) : Subsingleton (Ext (Z j) Y k) := by
  induction k generalizing j with
  | zero =>
    let : Subsingleton (Ext (row H Δ lam hlam j).X₂ Y 0) := term_ext_below H Δ lam hlam j 0 h
    have hi := SyzygyExt.pull_injective K (row_shortExact H Δ lam hlam j) Y 0
      (fun n hn => by omega)
    exact hi.subsingleton
  | succ k ih =>
    let : Subsingleton (Ext (row H Δ lam hlam j).X₂ Y (k+1)) := term_ext_below H Δ lam hlam j _ h
    have hi := SyzygyExt.pull_injective K (row_shortExact H Δ lam hlam j) Y (k+1) (by
      intro n hn
      have he : n = k := by omega
      subst n
      exact ih (j+1) (by omega))
    exact hi.subsingleton

def diagonalCycleEquiv (j : ℕ) : Ext (Z j) Y j ≃ₗ[K] Ext (T j) Y j :=
  SyzygyExt.pullEquiv K Y (row_shortExact H Δ lam hlam j) j
    (fun n hn => cycle_ext_below H Δ lam hlam (j+1) n (by omega))
    (cycle_ext_below H Δ lam hlam (j+1) j (by omega))

def stepCycleEquiv (j k : ℕ) (h : j ≤ k) :
    Ext (Z (j+1)) Y k ≃ₗ[K] Ext (Z j) Y (k+1) := by
  refine SyzygyExt.shiftEquiv K Y (row_shortExact H Δ lam hlam j) k ?_
    (term_ext_above H Δ lam hlam j (k+1) (by omega))
  rcases h.eq_or_lt with he|hl
  · exact Or.inl (cycle_ext_below H Δ lam hlam (j+1) k (by omega))
  · exact Or.inr (term_ext_above H Δ lam hlam j k hl)

theorem cycle_ext_even (j r : ℕ) :
    finrank K (Ext (Z j) Y (j+2*r)) = Nat.card (Layer H Δ (j+r)) := by
  induction r generalizing j with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    rw [(diagonalCycleEquiv H Δ lam hlam j).finrank_eq,term_ext_rank]
  | succ r ih =>
    rw [show j+2*(r+1) = j+1+2*r+1 by omega,
      ← (stepCycleEquiv H Δ lam hlam j (j+1+2*r) (by omega)).finrank_eq,ih]
    rw [show j+1+r = j+(r+1) by omega]

theorem cycle_ext_odd (j r : ℕ) : Subsingleton (Ext (Z j) Y (j+2*r+1)) := by
  induction r generalizing j with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    let : Subsingleton (Ext (Z (j+1)) Y j) := cycle_ext_below H Δ lam hlam (j+1) j (by omega)
    exact (stepCycleEquiv H Δ lam hlam j j le_rfl).symm.injective.subsingleton
  | succ r ih =>
    rw [show j+2*(r+1)+1 = j+1+2*r+1+1 by omega]
    let := ih (j+1)
    exact (stepCycleEquiv H Δ lam hlam j (j+1+2*r+1) (by omega)).symm.injective.subsingleton

end BGG.BGGGlobalDimension
