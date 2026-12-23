import BGG.CategoryO.SyzygyExtEquivalences
import BGG.CategoryO.BGGGlobalDimension
import BGG.CategoryO.VermaExtDominantCohomology

/-! Native Ext from each BGG term into the dominant simple is concentrated
in its term degree. Its dimension there counts the Weyl elements of that length. -/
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


def termExtEquiv (j k : ℕ) :
    Ext (T j) Y k ≃ₗ[K] (∀ w : Layer H Δ j, Ext (summand H Δ lam w) Y k) := by
  let := Fintype.ofFinite (Layer H Δ j)
  exact (SyzygyExt.firstIso K (splitIso H Δ lam hlam j) Y k).trans
    (SyzygyExt.firstSum K (summand H Δ lam (n:=j)) Y k)

include hlam in
theorem summand_ext_below {j : ℕ} (w : Layer H Δ j) (k : ℕ) (hk : k < j) :
    Subsingleton (Ext (summand H Δ lam w) Y k) := by
  have hw : k < Weight.weylLength H Δ w.val := by
    rw [Weight.weylLength_eq_rootWords_length,w.property]; exact hk
  exact DominantExt.off_length H Δ lam hlam w.val k hw.ne

theorem term_ext_below (j k : ℕ) (hk : k < j) : Subsingleton (Ext (T j) Y k) := by
  let (w : Layer H Δ j) : Subsingleton (Ext (summand H Δ lam w) Y k) :=
    summand_ext_below H Δ lam hlam w k hk
  exact (termExtEquiv H Δ lam hlam j k).injective.subsingleton

theorem term_ext_rank (j : ℕ) :
    finrank K (Ext (T j) Y j) = Nat.card (Layer H Δ j) := by
  let := Fintype.ofFinite (Layer H Δ j)
  have he (w : Layer H Δ j) : finrank K (Ext (summand H Δ lam w) Y j) = 1 := by
    have h := VermaExtDominantCohomology.finrank_ext H Δ lam hlam w.val j
    rw [Weight.weylLength_eq_rootWords_length,w.property,ite_eq_left rfl] at h
    exact h
  let (w : Layer H Δ j) : Module.Finite K (Ext (summand H Δ lam w) Y j) :=
    Module.finite_of_finrank_pos (by rw [he]; decide)
  rw [(termExtEquiv H Δ lam hlam j j).finrank_eq,Module.finrank_pi_fintype]
  simp only [he,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Nat.card_eq_fintype_card]

end BGG.BGGGlobalDimension
