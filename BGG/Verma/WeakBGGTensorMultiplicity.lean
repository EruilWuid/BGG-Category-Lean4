import BGG.Verma.WeakBGGExtremalTensorWeight
import BGG.Lie.BorelExteriorWeights
import BGG.Weight.TensorCharacter

/-! Actual Cartan multiplicity in the exterior tensor coefficient for a weak BGG term. -/
noncomputable section
namespace BGG.WeakBGGTensorMultiplicity
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Lie.BorelExteriorWeights
open scoped TensorProduct Classical BigOperators
attribute [local instance] Verma.simpleLieRingModule Verma.simpleLieModule
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- At the dot-orbit target each wedge label contributes a delta on its exterior weight. -/
theorem simple_character_shifted_exterior (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
    (w : (rootSystem H).weylGroup) (n : ℕ)
    (s : Set.powersetCard (Fin (finrank K (nNeg H Δ))) n) :
    weightCharacter (M := Verma.SimpleQuotient H Δ lam)
      (Center.dotAction H Δ w.val lam - exteriorWeight H Δ n s) =
      if exteriorWeight H Δ n s = w • Center.rho H Δ - Center.rho H Δ then 1 else 0 := by
  classical
  let ν := Center.dotAction H Δ w.val lam - exteriorWeight H Δ n s
  have hdot : Center.dotAction H Δ w.val lam =
      w • lam + (w • Center.rho H Δ - Center.rho H Δ) := by
    change w • (lam + Center.rho H Δ) - Center.rho H Δ = _
    rw [smul_add]; abel
  by_cases hs : exteriorWeight H Δ n s = w • Center.rho H Δ - Center.rho H Δ
  · rw [if_pos hs,hdot,hs,add_sub_cancel_right]
    exact Verma.simple_character_extremal H Δ lam hlam w
  · rw [if_neg hs]
    by_contra hn
    have he : ν - RootWords.rootSubsetSum (rootSystem H) (positiveSubset H Δ n s) =
        Center.dotAction H Δ w.val lam := by
      dsimp only [ν]
      rw [exteriorWeight_eq_neg_rootSubsetSum]
      abel
    obtain ⟨hν,_⟩ := WeakBGGExtremalTensorWeight.finite_simple_decomposition H Δ
      lam ν hlam w _ (positiveSubset_isPos H Δ n s) hn he
    apply hs
    change Center.dotAction H Δ w.val lam - exteriorWeight H Δ n s = w • lam at hν
    rw [hdot] at hν
    have h := eq_add_of_sub_eq hν
    exact (add_left_cancel h).symm

/-- For the diagonal Cartan action on the true exterior power of g/b tensored with L(lam),
the dot-orbit weight space is one-dimensional exactly in Weyl-length degree. -/
theorem finrank_dot_tensor_weightSpace (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
    (w : (rootSystem H).weylGroup) (n : ℕ) :
    finrank K (LieModule.weightSpace
      ((⋀[K]^n (Lie.BorelQuotient.Space H Δ)) ⊗[K] Verma.SimpleQuotient H Δ lam)
      (Center.dotAction H Δ w.val lam)) =
        if n = RootWords.length (rootSystem H) Δ w then 1 else 0 := by
  classical
  let E := Verma.SimpleQuotient H Δ lam
  letI := Verma.simpleQuotient_finite_of_dominantIntegral H Δ lam hlam
  let η := w • Center.rho H Δ - Center.rho H Δ
  let A := ⋀[K]^n (Lie.BorelQuotient.Space H Δ)
  change weightCharacter (M := A ⊗[K] E) (Center.dotAction H Δ w.val lam) = _
  rw [weightCharacter_tensor_finite (exteriorBasis H Δ n) (exteriorWeight H Δ n)
    (fun s h => lie_exteriorBasis H Δ n h s) (FiniteRepresentation.weightSemisimple (M := E) H)
    (fun _ => inferInstance)]
  simp only [simple_character_shifted_exterior H Δ lam hlam w n]
  have hh : weightCharacter (M := A) η =
      Nat.card {s : Set.powersetCard (Fin (finrank K (nNeg H Δ))) n // exteriorWeight H Δ n s = η} :=
    weightCharacter_eq_card_basis (exteriorBasis H Δ n) (exteriorWeight H Δ n)
      (fun s h => lie_exteriorBasis H Δ n h s) η
  have he : (∑ s : Set.powersetCard (Fin (finrank K (nNeg H Δ))) n,
      if exteriorWeight H Δ n s = η then 1 else 0 : ℕ) = weightCharacter (M := A) η := by
    rw [hh,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole] <;> simp
  exact he.trans (finrank_special_weightSpace H Δ n w)
end BGG.WeakBGGTensorMultiplicity
