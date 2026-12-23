import BGG.Weight.RootPairingLength

noncomputable section
namespace BGG.RootWords
open scoped Classical
variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [P.IsCrystallographic] [P.IsReduced]
  [Fintype ι] (B : P.Base)
local notation "W" => P.weylGroup
local notation "σ" => P.weylGroupToPerm

/-- Every maximum reverses the sign of every root. -/
theorem sign_of_max_length (w : W) (hw : ∀ v, length P B v ≤ length P B w)
    (i : ι) : B.IsPos (σ w i) ↔ ¬ B.IsPos i := by
  let := P.indexNeg
  have reverses (j : ι) (hj : B.IsPos j) : ¬ B.IsPos (σ w j) := by
    intro hp
    let r := RootPairing.weylGroup.ofIdx P j
    have hr : r⁻¹ = r := Subtype.ext (RootPairing.Equiv.reflection_inv P j)
    have hrr : r * r = 1 := by simpa only [hr] using inv_mul_cancel r
    obtain ⟨a, ha, hl⟩ := exists_length_word P B (w * r)
    have hn : ¬ B.IsPos (σ (word P B a) j) := by
      rw [ha]
      change ¬ B.IsPos (σ w (-j))
      rw [root_neg, RootPairing.Base.IsPos.neg_iff_not]
      exact not_not.mpr hp
    obtain ⟨b, _, hb, he⟩ := root_exchange P B a j hj hn
    change word P B b = word P B a * r at he
    rw [ha, mul_assoc, hrr, mul_one] at he
    have h := length_le_word P B b
    rw [he] at h
    have hm := hw (w * r)
    omega
  refine ⟨fun hp hi => reverses i hi hp, fun hi => ?_⟩
  have hn := reverses (-i) ((RootPairing.Base.IsPos.neg_iff_not B i).mpr hi)
  rw [root_neg, RootPairing.Base.IsPos.neg_iff_not] at hn
  exact not_not.mp hn

/-- The actual Weyl group has exactly one element of maximum word length. -/
theorem existsUnique_longest :
    ∃! w : W, ∀ v, length P B v ≤ length P B w := by
  classical
  have hinj : Function.Injective σ := by
    apply (injective_iff_map_eq_one σ).mpr
    intro u hu
    have he : inversions P B u = ∅ := by
      ext i
      simp [mem_inversions, hu]
    obtain ⟨a, ha, hl⟩ := exists_length_word P B u
    rw [length_eq_card_inversions, he, Finset.card_empty] at hl
    have hnil := List.length_eq_zero_iff.mp hl
    subst a
    exact ha.symm
  let : Finite W := Finite.of_injective σ hinj
  let := Fintype.ofFinite W
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image (Finset.univ : Finset W)
    (length P B) Finset.univ_nonempty
  have hm (v : W) := hw v (Finset.mem_univ v)
  refine ⟨w, hm, ?_⟩
  intro v hv
  have hi (u : W) : length P B u ≤ length P B w⁻¹ := by
    rw [length_inv]
    exact hm u
  have he : inversions P B (w⁻¹ * v) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hp, hn⟩ := (mem_inversions P B _ j).mp hj
    apply hn
    change B.IsPos (σ w⁻¹ (σ v j))
    exact (sign_of_max_length P B _ hi _).mpr
      (fun h => (sign_of_max_length P B _ hv _).mp h hp)
  obtain ⟨a, ha, hl⟩ := exists_length_word P B (w⁻¹ * v)
  rw [length_eq_card_inversions, he, Finset.card_empty] at hl
  have hnil := List.length_eq_zero_iff.mp hl
  subst a
  have hone : w⁻¹ * v = 1 := ha.symm
  exact (inv_mul_eq_one.mp hone).symm

/-- The unique longest Weyl element for this base. -/
def longest : W := (existsUnique_longest P B).exists.choose

/-- Every Weyl element has length bounded by that of the chosen longest element. -/
theorem length_longest (v : W) : length P B v ≤ length P B (longest P B) :=
  (existsUnique_longest P B).exists.choose_spec v

end BGG.RootWords
