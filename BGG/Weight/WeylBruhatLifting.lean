import BGG.Weight.WeylBruhat

noncomputable section
namespace BGG.Weight
open Module LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "ℓ" => weylLength H Δ
local notation "S" => weylSimple H Δ

theorem simple_desc_le (i : Δ.support) (u : (rootSystem H).weylGroup)
    (h : ¬ ℓ u < ℓ (S i * u)) : WeylBruhatLE H Δ (S i * u) u := by
  have ht := weylBruhatLE_mul_simpleMax H Δ i u
  simpa only [weylSimpleMax, if_neg h] using ht

def weylSimpleMin (i : Δ.support) (u : (rootSystem H).weylGroup) :=
  if ℓ u < ℓ (S i * u) then u else S i * u

theorem simpleMin_mono {u v : (rootSystem H).weylGroup} (h : WeylBruhatLE H Δ u v) (i : Δ.support) :
    WeylBruhatLE H Δ (weylSimpleMin H Δ i u) (weylSimpleMin H Δ i v) := by
  induction h with
  | refl => exact .refl
  | @tail v w _ hs ih =>
    apply ih.trans
    unfold weylSimpleMin
    split_ifs with hv hw hw
    · exact .single hs
    · rcases weylBruhatStep_simple_mul_or_eq H Δ hs i with ht | he
      · exact (Relation.ReflTransGen.single (weylBruhatStep_simple_mul H Δ v i hv)).trans (.single ht)
      · have hh := congrArg (fun a => S i * a) he
        rw [← mul_assoc, weylSimple_mul_self, one_mul] at hh
        rw [hh]
    · exact (simple_desc_le H Δ i v hv).trans (.single hs)
    · rcases weylBruhatStep_simple_mul_or_eq H Δ hs i with ht | he
      · exact .single ht
      · obtain ⟨_, _, _, hlt⟩ := hs
        exact (hv (by rwa [he])).elim



theorem lifting_mixed {u v : (rootSystem H).weylGroup} (h : WeylBruhatLE H Δ u v) (i : Δ.support)
    (hu : ℓ u < ℓ (S i * u)) (hv : ¬ ℓ v < ℓ (S i * v)) :
    WeylBruhatLE H Δ u (S i * v) ∧ WeylBruhatLE H Δ (S i * u) v :=
  ⟨by simpa [weylSimpleMin, hu, hv] using simpleMin_mono H Δ h i,
   by simpa [weylSimpleMax, hu, hv] using weylBruhatLE_simpleMax_mono H Δ h i⟩

theorem lifting_both_desc {u v : (rootSystem H).weylGroup} (h : WeylBruhatLE H Δ u v)
    (i : Δ.support) (hu : ¬ ℓ u < ℓ (S i * u)) (hv : ¬ ℓ v < ℓ (S i * v)) :
    WeylBruhatLE H Δ (S i * u) (S i * v) := by
  simpa [weylSimpleMin, hu, hv] using simpleMin_mono H Δ h i

theorem lifting_both_asc {u v : (rootSystem H).weylGroup} (h : WeylBruhatLE H Δ u v)
    (i : Δ.support) (hu : ℓ u < ℓ (S i * u)) (hv : ℓ v < ℓ (S i * v)) :
    WeylBruhatLE H Δ (S i * u) (S i * v) := by
  simpa [weylSimpleMax, hu, hv] using weylBruhatLE_simpleMax_mono H Δ h i

theorem mixed_gap_two {u v : (rootSystem H).weylGroup} (h : WeylBruhatLE H Δ u v) (i : Δ.support)
    (hu : ℓ u < ℓ (S i * u)) (hv : ¬ ℓ v < ℓ (S i * v)) (hg : ℓ v = ℓ u + 2) :
    S i * u ≠ S i * v ∧ ∀ x : (rootSystem H).weylGroup,
      (WeylBruhatLE H Δ u x ∧ WeylBruhatLE H Δ x v ∧ ℓ x = ℓ u + 1) ↔
        x = S i * u ∨ x = S i * v := by
  have hsu := weylLength_simple_mul H Δ u i
  have hsv := weylLength_simple_mul H Δ v i
  have h1 := lifting_mixed H Δ h i hu hv
  constructor
  · intro he
    have he' := mul_left_cancel he
    have := congrArg (weylLength H Δ) he'
    omega
  · intro x
    constructor
    · rintro ⟨hx,hy,hl⟩
      by_cases ha : ℓ x < ℓ (S i * x)
      · right
        rcases weylBruhatLE_eq_or_length_lt H Δ (lifting_mixed H Δ hy i ha hv).1 with he | ht
        · exact he
        · omega
      · left
        rcases weylBruhatLE_eq_or_length_lt H Δ (lifting_mixed H Δ hx i hu ha).2 with he | ht
        · exact he.symm
        · omega
    · rintro (rfl | rfl)
      · exact ⟨.single (weylBruhatStep_simple_mul H Δ u i hu), h1.2, by omega⟩
      · exact ⟨h1.1, simple_desc_le H Δ i v hv, by omega⟩

end BGG.Weight
