import BGG.Weight.WeylLength

/-! Root-sign exchange and inversion counting for the actual Weyl group. -/
noncomputable section
namespace BGG.Weight
open Module LieAlgebra.IsKilling
open scoped Classical

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "σ" => RootPairing.weylGroupToPerm (rootSystem H)
local instance weylRootIndexNeg : InvolutiveNeg H.root := (rootSystem H).indexNeg

/-- The Weyl action commutes with negation of root indices. -/
@[simp] theorem weylRoot_neg (w : W) (i : H.root) : σ w (-i) = -(σ w i) := by
  apply (rootSystem H).root.injective
  change (rootSystem H).root (σ w (-i)) =
    (rootSystem H).root ((rootSystem H).reflectionPerm (σ w i) (σ w i))
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  rw [← RootPairing.weylGroup_apply_root, ← RootPairing.weylGroup_apply_root]
  change w • (rootSystem H).root ((rootSystem H).reflectionPerm i i) = _
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, smul_neg]

/-- Conjugating a root reflection gives the reflection in the transported root. -/
theorem weyl_reflection_conjugate (w : W) (i : H.root) :
    RootPairing.weylGroup.ofIdx (rootSystem H) (σ w i) =
      w * RootPairing.weylGroup.ofIdx (rootSystem H) i * w⁻¹ := by
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective (rootSystem H)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv,
    RootPairing.weylGroup.ofIdx, RootPairing.Equiv.weightHom_apply,
    RootPairing.Equiv.reflection_weightEquiv]
  apply LinearEquiv.ext
  intro x
  change (rootSystem H).reflection (w.val.indexEquiv i) x =
    w.val.weightEquiv ((rootSystem H).reflection i (w.val.weightEquiv.symm x))
  rw [w.val.weightEquiv_reflection]
  simp

/-- Root-sign exchange: a positive root sent negative allows deletion of one letter. -/
theorem weylWord_root_exchange (a : List Δ.support) (i : H.root)
    (hi : Δ.IsPos i) (hneg : ¬ Δ.IsPos (σ (weylWord H Δ a) i)) :
    ∃ b : List Δ.support, b.Sublist a ∧ b.length + 1 = a.length ∧
      weylWord H Δ b = weylWord H Δ a * RootPairing.weylGroup.ofIdx (rootSystem H) i := by
  induction a with
  | nil => simp at hneg; exact (hneg hi).elim
  | cons j a ih =>
    by_cases hpos : Δ.IsPos (σ (weylWord H Δ a) i)
    · have hj : σ (weylWord H Δ a) i = j.val := by
        have hn : ¬ Δ.IsPos ((rootSystem H).reflectionPerm j (σ (weylWord H Δ a) i)) := hneg
        exact not_not.mp ((simpleReflection_isPos_iff H Δ hpos j).not.mp hn)
      refine ⟨a, List.sublist_cons_self _ _, by simp, ?_⟩
      have hc := weyl_reflection_conjugate H (weylWord H Δ a) i
      rw [hj] at hc
      change weylSimple H Δ j = weylWord H Δ a *
        RootPairing.weylGroup.ofIdx (rootSystem H) i * (weylWord H Δ a)⁻¹ at hc
      have hc' : weylWord H Δ a * RootPairing.weylGroup.ofIdx (rootSystem H) i =
          weylSimple H Δ j * weylWord H Δ a := by rw [hc]; group
      rw [weylWord_cons, mul_assoc, hc', ← mul_assoc, weylSimple_mul_self, one_mul]
    · obtain ⟨b, hb, hl, he⟩ := ih hpos
      refine ⟨j :: b, hb.cons_cons j, by simpa using congrArg Nat.succ hl, ?_⟩
      rw [weylWord_cons, he, weylWord_cons, mul_assoc]

/-- A negative simple-root image forces a strict right descent. -/
theorem weylLength_mul_simple_lt_of_not_isPos (w : W) (i : Δ.support)
    (hneg : ¬ Δ.IsPos (σ w i)) :
    weylLength H Δ (w * weylSimple H Δ i) < weylLength H Δ w := by
  obtain ⟨a, ha, rfl⟩ := exists_weylReduced H Δ w
  obtain ⟨b, _, hl, hb⟩ := weylWord_root_exchange H Δ a i
    (Δ.isPos_of_mem_support i.property) hneg
  change weylWord H Δ b = weylWord H Δ a * weylSimple H Δ i at hb
  rw [ha, ← hb]
  exact lt_of_le_of_lt (weylLength_word_le H Δ b) (by omega)

/-- A strict simple right descent lowers length by exactly one. -/
theorem weylLength_right_descent_iff (w : W) (i : Δ.support) :
    weylLength H Δ (w * weylSimple H Δ i) < weylLength H Δ w ↔
      weylLength H Δ (w * weylSimple H Δ i) + 1 = weylLength H Δ w := by
  have hb := weylLength_mul_le H Δ (w * weylSimple H Δ i) (weylSimple H Δ i)
  simp only [mul_assoc, weylSimple_mul_self, mul_one, weylLength_simple] at hb
  omega

/-- A positive simple-root image forces an increase of exactly one. -/
theorem weylLength_mul_simple_of_isPos (w : W) (i : Δ.support)
    (hpos : Δ.IsPos (σ w i)) :
    weylLength H Δ (w * weylSimple H Δ i) = weylLength H Δ w + 1 := by
  have hn : ¬ Δ.IsPos (σ (w * weylSimple H Δ i) i) := by
    change ¬ Δ.IsPos (σ w (-i.val))
    rw [weylRoot_neg, RootPairing.Base.IsPos.neg_iff_not]
    exact not_not.mpr hpos
  have h := (weylLength_right_descent_iff H Δ _ i).mp
    (weylLength_mul_simple_lt_of_not_isPos H Δ _ i hn)
  simpa only [mul_assoc, weylSimple_mul_self, mul_one] using h.symm

/-- Root signs exactly characterize simple right descents. -/
theorem weylLength_mul_simple_lt_iff (w : W) (i : Δ.support) :
    weylLength H Δ (w * weylSimple H Δ i) < weylLength H Δ w ↔
      ¬ Δ.IsPos (σ w i) := by
  constructor
  · intro h hp
    have := weylLength_mul_simple_of_isPos H Δ w i hp
    omega
  · exact weylLength_mul_simple_lt_of_not_isPos H Δ w i

/-- Right multiplication by a simple reflection changes length by exactly one. -/
theorem weylLength_mul_simple (w : W) (i : Δ.support) :
    weylLength H Δ (w * weylSimple H Δ i) = weylLength H Δ w + 1 ∨
      weylLength H Δ (w * weylSimple H Δ i) + 1 = weylLength H Δ w := by
  by_cases hp : Δ.IsPos (σ w i)
  · exact Or.inl (weylLength_mul_simple_of_isPos H Δ w i hp)
  · exact Or.inr ((weylLength_right_descent_iff H Δ w i).mp
      (weylLength_mul_simple_lt_of_not_isPos H Δ w i hp))

/-- Left multiplication also changes actual simple length by exactly one. -/
theorem weylLength_simple_mul (w : W) (i : Δ.support) :
    weylLength H Δ (weylSimple H Δ i * w) = weylLength H Δ w + 1 ∨
      weylLength H Δ (weylSimple H Δ i * w) + 1 = weylLength H Δ w := by
  have h := weylLength_mul_simple H Δ w⁻¹ i
  have he : w⁻¹ * weylSimple H Δ i = (weylSimple H Δ i * w)⁻¹ := by simp
  simpa only [he, weylLength_inv] using h

/-- Away from the chosen simple root, reflection transports inversions under right multiplication. -/
theorem weylInversions_erase_transport (w : W) (i : Δ.support) (j : H.root)
    (hj : j ∈ (weylInversions H Δ w).erase i.val) :
    (rootSystem H).reflectionPerm i j ∈
      (weylInversions H Δ (w * weylSimple H Δ i)).erase i.val := by
  rw [Finset.mem_erase, mem_weylInversions] at hj ⊢
  have hp := hj.2.1.reflectionPerm i.property hj.1
  have hn : (rootSystem H).reflectionPerm i j ≠ i.val :=
    (simpleReflection_isPos_iff H Δ hp i).mp (by simpa using hj.2.1)
  refine ⟨hn, hp, ?_⟩
  change ¬ Δ.IsPos (σ w ((rootSystem H).reflectionPerm i ((rootSystem H).reflectionPerm i j)))
  simpa using hj.2.2

/-- The inversion sets have equal cardinalities after removing the exceptional simple root. -/
theorem card_weylInversions_erase_mul_simple (w : W) (i : Δ.support) :
    ((weylInversions H Δ w).erase i.val).card =
      ((weylInversions H Δ (w * weylSimple H Δ i)).erase i.val).card := by
  apply Finset.card_equiv ((rootSystem H).reflectionPerm i)
  intro j
  constructor
  · exact weylInversions_erase_transport H Δ w i j
  · intro hj
    have h := weylInversions_erase_transport H Δ (w * weylSimple H Δ i) i _ hj
    simpa only [mul_assoc, weylSimple_mul_self, mul_one,
      RootPairing.reflectionPerm_self] using h

/-- At the exceptional simple root, right multiplication reverses membership. -/
theorem simple_mem_weylInversions_mul_iff (w : W) (i : Δ.support) :
    i.val ∈ weylInversions H Δ (w * weylSimple H Δ i) ↔ Δ.IsPos (σ w i) := by
  rw [mem_weylInversions]
  change (Δ.IsPos i.val ∧ ¬ Δ.IsPos (σ w (-i.val))) ↔ _
  rw [weylRoot_neg, RootPairing.Base.IsPos.neg_iff_not]
  simp only [Δ.isPos_of_mem_support i.property, true_and, not_not]

/-- A positive simple-root image adds exactly one inversion under right multiplication. -/
theorem card_weylInversions_mul_simple_of_isPos (w : W) (i : Δ.support)
    (hp : Δ.IsPos (σ w i)) :
    (weylInversions H Δ (w * weylSimple H Δ i)).card =
      (weylInversions H Δ w).card + 1 := by
  have hn : i.val ∉ weylInversions H Δ w := by
    intro hm
    exact ((mem_weylInversions H Δ w i).mp hm).2 hp
  have hm := (simple_mem_weylInversions_mul_iff H Δ w i).mpr hp
  have hc := card_weylInversions_erase_mul_simple H Δ w i
  rw [Finset.erase_eq_of_notMem hn] at hc
  have he := Finset.card_erase_add_one hm
  omega

/-- A negative simple-root image removes exactly one inversion under right multiplication. -/
theorem card_weylInversions_mul_simple_of_not_isPos (w : W) (i : Δ.support)
    (hn : ¬ Δ.IsPos (σ w i)) :
    (weylInversions H Δ (w * weylSimple H Δ i)).card + 1 =
      (weylInversions H Δ w).card := by
  have hm : i.val ∈ weylInversions H Δ w :=
    (mem_weylInversions H Δ w i).mpr ⟨Δ.isPos_of_mem_support i.property, hn⟩
  have hnm : i.val ∉ weylInversions H Δ (w * weylSimple H Δ i) :=
    (simple_mem_weylInversions_mul_iff H Δ w i).not.mpr hn
  have hc := card_weylInversions_erase_mul_simple H Δ w i
  rw [Finset.erase_eq_of_notMem hnm] at hc
  have he := Finset.card_erase_add_one hm
  omega

/-- The actual simple-reflection length equals the number of positive roots sent negative. -/
theorem weylLength_eq_card_inversions (w : W) :
    weylLength H Δ w = (weylInversions H Δ w).card := by
  generalize hlen : weylLength H Δ w = n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases hw : w = 1
    · subst w
      simpa using hlen.symm
    obtain ⟨i, hi⟩ := exists_weylLength_right_descent H Δ w hw
    have hl := (weylLength_right_descent_iff H Δ w i).mp hi
    have hs := (weylLength_mul_simple_lt_iff H Δ w i).mp hi
    have hc := card_weylInversions_mul_simple_of_not_isPos H Δ w i hs
    have he := ih (weylLength H Δ (w * weylSimple H Δ i)) (by omega)
      (w * weylSimple H Δ i) rfl
    omega

/-- No positive root is sent negative precisely for the identity Weyl element. -/
@[simp] theorem weylInversions_eq_empty_iff (w : W) :
    weylInversions H Δ w = ∅ ↔ w = 1 := by
  rw [← Finset.card_eq_zero, ← weylLength_eq_card_inversions, weylLength_eq_zero_iff]

/-- Inverse elements have the same number of positive-root inversions. -/
theorem card_weylInversions_inv (w : W) :
    (weylInversions H Δ w⁻¹).card = (weylInversions H Δ w).card := by
  rw [← weylLength_eq_card_inversions, ← weylLength_eq_card_inversions, weylLength_inv]

/-- Every actual root reflection is an involution in the Weyl group. -/
@[simp] theorem weylReflection_mul_self (i : H.root) :
    RootPairing.weylGroup.ofIdx (rootSystem H) i *
      RootPairing.weylGroup.ofIdx (rootSystem H) i = 1 := by
  have hi : (RootPairing.weylGroup.ofIdx (rootSystem H) i)⁻¹ =
      RootPairing.weylGroup.ofIdx (rootSystem H) i := by
    apply Subtype.ext
    exact RootPairing.Equiv.reflection_inv (rootSystem H) i
  simpa only [hi] using inv_mul_cancel (RootPairing.weylGroup.ofIdx (rootSystem H) i)

/-- The root-sign exchange argument applies to every positive-root reflection. -/
theorem weylLength_mul_reflection_lt_of_not_isPos (w : W) (i : H.root)
    (hi : Δ.IsPos i) (hn : ¬ Δ.IsPos (σ w i)) :
    weylLength H Δ (w * RootPairing.weylGroup.ofIdx (rootSystem H) i) <
      weylLength H Δ w := by
  obtain ⟨a, ha, rfl⟩ := exists_weylReduced H Δ w
  obtain ⟨b, _, hl, hb⟩ := weylWord_root_exchange H Δ a i hi hn
  rw [ha, ← hb]
  exact lt_of_le_of_lt (weylLength_word_le H Δ b) (by omega)

/-- A positive image of a positive root gives a strict length increase under its reflection. -/
theorem weylLength_mul_reflection_gt_of_isPos (w : W) (i : H.root)
    (hi : Δ.IsPos i) (hp : Δ.IsPos (σ w i)) :
    weylLength H Δ w <
      weylLength H Δ (w * RootPairing.weylGroup.ofIdx (rootSystem H) i) := by
  have hn : ¬ Δ.IsPos (σ (w * RootPairing.weylGroup.ofIdx (rootSystem H) i) i) := by
    change ¬ Δ.IsPos (σ w (-i))
    rw [weylRoot_neg, RootPairing.Base.IsPos.neg_iff_not]
    exact not_not.mpr hp
  have h := weylLength_mul_reflection_lt_of_not_isPos H Δ
    (w * RootPairing.weylGroup.ofIdx (rootSystem H) i) i hi hn
  simpa only [mul_assoc, weylReflection_mul_self, mul_one] using h

/-- The sign criterion connecting positive-root reflections to strict length descent. -/
theorem weylLength_mul_reflection_lt_iff (w : W) (i : H.root) (hi : Δ.IsPos i) :
    weylLength H Δ (w * RootPairing.weylGroup.ofIdx (rootSystem H) i) <
      weylLength H Δ w ↔ ¬ Δ.IsPos (σ w i) := by
  constructor
  · intro hl hp
    exact (not_lt_of_gt (weylLength_mul_reflection_gt_of_isPos H Δ w i hi hp)) hl
  · exact weylLength_mul_reflection_lt_of_not_isPos H Δ w i hi

/-- Strong exchange for an actual positive-root reflection decreasing length. -/
theorem weylWord_strong_exchange (a : List Δ.support) (i : H.root) (hi : Δ.IsPos i)
    (hl : weylLength H Δ (weylWord H Δ a * RootPairing.weylGroup.ofIdx (rootSystem H) i) <
      weylLength H Δ (weylWord H Δ a)) :
    ∃ b : List Δ.support, b.Sublist a ∧ b.length + 1 = a.length ∧
      weylWord H Δ b = weylWord H Δ a * RootPairing.weylGroup.ofIdx (rootSystem H) i :=
  weylWord_root_exchange H Δ a i hi ((weylLength_mul_reflection_lt_iff H Δ _ i hi).mp hl)

end BGG.Weight



