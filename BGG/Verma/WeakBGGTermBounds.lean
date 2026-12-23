import BGG.Verma.WeakBGGTopTerm
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The actual relative complex is bounded by the number of positive roots. -/
noncomputable section
namespace BGG.Verma.WeakBGGTerms
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

attribute [local instance] borelModule borelTower

/-- In degrees beyond the longest element the actual induced term is zero. -/
theorem term_subsingleton_above (n : ℕ)
    (hn : RootWords.length (rootSystem H) Δ (RootWords.longest (rootSystem H) Δ) < n) :
    Subsingleton (Term H Δ n) := by
  rw [WeakBGGTopTerm.length_eq_finrank] at hn
  have hf : finrank K (Fiber H Δ n) = 0 := by
    change finrank K (⋀[K]^n (Lie.BorelQuotient.Space H Δ)) = 0
    rw [exteriorPower.finrank_eq, ← (Lie.BorelQuotient.negativeEquiv H Δ).finrank_eq,
      Nat.choose_eq_zero_of_lt hn]
  letI : Subsingleton (Fiber H Δ n) := Module.finrank_zero_iff.mp hf
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨t, rfl⟩ := (Induction.relations (V := Fiber H Δ n)
    (PBW.envelopingMap (bPos H Δ).incl)).mkQ_surjective x
  have ht : t = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [ht, map_zero]

end BGG.Verma.WeakBGGTerms
