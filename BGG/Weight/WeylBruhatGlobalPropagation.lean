import BGG.Weight.WeylBruhatDiamondPropagation
import BGG.Weight.WeylLongestComplement
import BGG.Weight.DotBruhat

noncomputable section
namespace BGG.Weight
open LieAlgebra.IsKilling
open scoped BigOperators
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "ℓ" => weylLength H Δ
local notation "S" => weylSimple H Δ

theorem nonzero_all_covers (a : (rootSystem H).weylGroup → (rootSystem H).weylGroup → K)
    (hRow : ∀ u : (rootSystem H).weylGroup, ℓ u < ℓ (RootWords.longest (rootSystem H) Δ) →
      ∃ v, WeylBruhatLE H Δ u v ∧ ℓ v = ℓ u+1 ∧ a u v ≠ 0)
    (square : ∀ (u v : (rootSystem H).weylGroup), WeylBruhatLE H Δ u v →
      ℓ v = ℓ u+2 → ∀ [Fintype (Mid H Δ u v)], ∑ z : Mid H Δ u v, a u z * a z v = 0)
    {u v : (rootSystem H).weylGroup} (hv : WeylBruhatLE H Δ u v) (hl : ℓ v = ℓ u+1) : a u v ≠ 0 := by
  classical
  let t := RootWords.longest (rootSystem H) Δ
  have bound (x : (rootSystem H).weylGroup) : ℓ x ≤ ℓ t := by
    rw [weylLength_eq_card_inversions, weylLength_eq_card_inversions]
    change (RootWords.inversions (rootSystem H) Δ x).card ≤ (RootWords.inversions (rootSystem H) Δ t).card
    rw [← RootWords.length_eq_card_inversions, ← RootWords.length_eq_card_inversions]; exact RootWords.length_longest _ Δ x
  generalize hd : ℓ t - ℓ u = d
  induction d using Nat.strong_induction_on generalizing u v with
  | h d ih =>
    have hlt : ℓ u < ℓ t := by have := bound v; omega
    obtain ⟨i, hsi⟩ := exists_simple_left_ascent H Δ u hlt
    have hu : ℓ u < ℓ (S i*u) := by omega
    have transfer (z : (rootSystem H).weylGroup) (hz : WeylBruhatLE H Δ u z) (hlz : ℓ z = ℓ u+1) :
        a u (S i*u) ≠ 0 ↔ a u z ≠ 0 := by
      by_cases he : S i*u = z
      · rw [he]
      have ha : ℓ z < ℓ (S i*z) := by
        by_contra hn
        rcases weylBruhatLE_eq_or_length_lt H Δ (lifting_mixed H Δ hz i hu hn).2 with h | h
        · exact he h
        · omega
      have ha' := weylLength_simple_mul H Δ z i
      have huz := lifting_both_asc H Δ hz i hu ha
      have htop := (Relation.ReflTransGen.single (weylBruhatStep_simple_mul H Δ u i hu)).trans huz
      have hg : ℓ (S i*z) = ℓ u+2 := by omega
      letI : Finite (Mid H Δ u (S i*z)) := Nat.finite_of_card_ne_zero (by rw [rank_two_thin H Δ htop hg]; decide)
      letI := Fintype.ofFinite (Mid H Δ u (S i*z))
      let x : Mid H Δ u (S i*z) := ⟨S i*u, .single (weylBruhatStep_simple_mul H Δ u i hu), huz, hsi⟩
      let y : Mid H Δ u (S i*z) := ⟨z, hz, .single (weylBruhatStep_simple_mul H Δ z i ha), hlz⟩
      have hxy : x ≠ y := fun h => he (congrArg Subtype.val h)
      have hux : a (S i*u) (S i*z) ≠ 0 := ih _ (by have := bound (S i*u); omega) huz (by omega) rfl
      have huy : a z (S i*z) ≠ 0 := ih _ (by have := bound z; omega)
        (.single (weylBruhatStep_simple_mul H Δ z i ha)) (by omega) rfl
      exact ⟨fun hx => (propagate_diamond H Δ htop hg a (square _ _ htop hg) x y hxy hx hux).1,
        fun hy => (propagate_diamond H Δ htop hg a (square _ _ htop hg) y x hxy.symm hy huy).1⟩
    obtain ⟨z, hz, hlz, hnz⟩ := hRow u hlt
    exact (transfer v hv hl).mp ((transfer z hz hlz).mpr hnz)

end BGG.Weight