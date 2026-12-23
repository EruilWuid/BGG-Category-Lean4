import BGG.CategoryO.BGGVermaDimension
import BGG.CategoryO.RestrictedDualExt
import BGG.CategoryO.SyzygyExtEquivalences
import BGG.CategoryO.ExtFinite

/-! Ext from an orbit Verma into the finite-dimensional simple.
Duality reduces the calculation to applying Hom into a costandard object
to the BGG resolution. Only the matching length contributes. -/
set_option Elab.async false
noncomputable section
namespace BGG.DominantExt
open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling Module
open Verma Verma.BGGSyzygies Verma.WeakBGGRegularSplitting
open scoped ModuleCat.Algebra Classical
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
attribute [local instance] VermaHigherExtBounds.linkage_enoughProjectives
  VermaHigherExtBounds.linkage_hasExt
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "hτ" => Chevalley.rootAntiInvolution_cartan H Δ
local notation "μ" => Center.dotAction H Δ
local notation "Y" => NativeVermaExtensions.simpleObj H Δ lam
local notation "M" => NativeVermaExtensions.vermaObj H Δ
local notation "D" => HighestWeightDuality.dualVermaObj H Δ τ hτ
local notation "T" => termObj H Δ lam hlam
local notation "Z" => cycleObj H Δ lam hlam
local notation "ℓ" => RootWords.length (rootSystem H) Δ
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

variable (w : (rootSystem H).weylGroup)
local notation "A" => D (μ w.val lam)

theorem term_rank (j : ℕ) :
    finrank K (Ext (T j) A 0) = if j = ℓ w then 1 else 0 := by
  obtain ⟨F,hF,_⟩ := exists_regularFlag H Δ lam hlam j
  refine (Ext.linearEquiv₀ (R := K)).finrank_eq.trans ?_
  exact (StandardFiltration.finrank_hom_dualVerma_eq_multiplicity H Δ τ hτ _ F _).trans (hF w)

theorem term_other (j : ℕ) (hj : j ≠ ℓ w) : Subsingleton (Ext (T j) A 0) := by
  let := ExtFinite.categoryO_ext_finite H Δ (T j) A 0
  exact Module.finrank_zero_iff.mp ((term_rank H Δ lam hlam w j).trans (ite_eq_right hj))

theorem term_positive (j n : ℕ) : Subsingleton (Ext (T j) A (n+1)) := by
  obtain ⟨F,_,_⟩ := exists_regularFlag H Δ lam hlam j
  exact StandardFiltration.ext_succ_dualVerma_subsingleton H Δ τ hτ n _ F _

theorem cycle_other (j : ℕ) (hj : j ≠ ℓ w) : Subsingleton (Ext (Z j) A 0) := by
  let : Subsingleton (Ext (row H Δ lam hlam j).X₂ A 0) := term_other H Δ lam hlam w j hj
  exact (SyzygyExt.pull_injective K (row_shortExact H Δ lam hlam j) A 0 (by omega)).subsingleton

def cycleShift (j n : ℕ) : Ext (Z (j+1)) A n ≃ₗ[K] Ext (Z j) A (n+1) := by
  refine SyzygyExt.shiftEquiv K A (row_shortExact H Δ lam hlam j) n ?_
    (term_positive H Δ lam hlam w j n)
  cases n with
  | zero =>
    by_cases h : j = ℓ w
    · exact Or.inl (cycle_other H Δ lam hlam w (j+1) (by omega))
    · exact Or.inr (term_other H Δ lam hlam w j h)
  | succ n => exact Or.inr (term_positive H Δ lam hlam w j n)

theorem cycle_rank (j n : ℕ) :
    finrank K (Ext (Z j) A n) = if j+n = ℓ w then 1 else 0 := by
  induction n generalizing j with
  | zero =>
    rw [Nat.add_zero]
    by_cases hj : j = ℓ w
    · let e := SyzygyExt.pullEquiv K A (row_shortExact H Δ lam hlam j) 0 (by omega)
        (cycle_other H Δ lam hlam w (j+1) (by omega))
      exact e.finrank_eq.trans (term_rank H Δ lam hlam w j)
    · let := cycle_other H Δ lam hlam w j hj
      rw [ite_eq_right hj, Module.finrank_zero_of_subsingleton]
  | succ n ih =>
    rw [← (cycleShift H Δ lam hlam w j n).finrank_eq, ih, show j+1+n = j+(n+1) by omega]

include hlam in
theorem rank (n : ℕ) :
    finrank K (Ext (M (μ w.val lam)) Y n) =
      if n = Weight.weylLength H Δ w then 1 else 0 := by
  let e := (CategoryODuality.extDual H Δ (M (μ w.val lam)) Y n).trans
    (SyzygyExt.firstIso K (StandardFiltrationCriterion.simpleDualIso H Δ τ hτ lam) A n)
  have he := cycle_rank H Δ lam hlam w 0 n
  rw [zero_add] at he
  rw [Weight.weylLength_eq_rootWords_length]
  exact e.finrank_eq.trans he

include hlam in
theorem off_length (n : ℕ) (hn : n ≠ Weight.weylLength H Δ w) :
    Subsingleton (Ext (M (μ w.val lam)) Y n) := by
  let := ExtFinite.categoryO_ext_finite H Δ (M (μ w.val lam)) Y n
  exact Module.finrank_zero_iff.mp ((rank H Δ lam hlam w n).trans (ite_eq_right hn))

end BGG.DominantExt
