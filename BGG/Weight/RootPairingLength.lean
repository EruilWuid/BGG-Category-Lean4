import BGG.Weight.RootPairingWords

/-! Actual minimum simple-root word length equals inversion count for any finite root pairing. -/
noncomputable section
namespace BGG.RootWords
open Module
open scoped Classical
variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [P.IsCrystallographic] [P.IsReduced]
  [Fintype ι] (B : P.Base)
local notation "W" => P.weylGroup
local notation "σ" => P.weylGroupToPerm

/-- The minimum actual simple-reflection word length, using a proved minimal word. -/
def length (w : W) : ℕ := ((exists_minimal_word P B w).choose).length

/-- The chosen true minimum is attained by an actual word. -/
theorem exists_length_word (w : W) :
    ∃ a : List B.support, word P B a=w ∧ a.length=length P B w :=
  ⟨(exists_minimal_word P B w).choose,(exists_minimal_word P B w).choose_spec.1,rfl⟩

/-- The actual minimum is at most the length of every representing word. -/
theorem length_le_word (a : List B.support) : length P B (word P B a)≤a.length :=
  (exists_minimal_word P B (word P B a)).choose_spec.2 a rfl

/-- Actual simple-reflection minimum length is invariant under inversion. -/
theorem length_inv (w : W) : length P B w⁻¹=length P B w := by
  have h (v : W) : length P B v⁻¹≤length P B v := by
    obtain ⟨a,ha,hl⟩ := exists_length_word P B v
    have ht := length_le_word P B a.reverse
    simpa only [word_reverse,ha,List.length_reverse,hl] using ht
  exact le_antisymm (h w) (by simpa using h w⁻¹)

/-- Actual positive roots carried negative by the actual Weyl permutation. -/
def inversions (w : W) : Finset ι :=
  Finset.univ.filter (fun i => B.IsPos i ∧ ¬B.IsPos (σ w i))

@[simp] theorem mem_inversions (w : W) (i : ι) :
    i∈inversions P B w ↔ B.IsPos i ∧ ¬B.IsPos (σ w i) := by simp [inversions]

@[simp] theorem inversions_one : inversions P B 1=∅ := by ext i; simp

/-- The Weyl action commutes with negation of root indices. -/
@[simp] theorem root_neg (w : W) (i : ι) :
    letI := P.indexNeg
    σ w (-i) = -(σ w i) := by
  letI := P.indexNeg
  apply P.root.injective
  change P.root (σ w (-i)) =
    P.root (P.reflectionPerm (σ w i) (σ w i))
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  rw [← RootPairing.weylGroup_apply_root, ← RootPairing.weylGroup_apply_root]
  change w • P.root (P.reflectionPerm i i) = _
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, smul_neg]

/-- Away from the chosen simple root, reflection transports inversions under right multiplication. -/
theorem inversions_erase_transport (w : W) (i : B.support) (j : ι)
    (hj : j ∈ (inversions P B w).erase i.val) :
    P.reflectionPerm i j ∈
      (inversions P B (w * simple P B i)).erase i.val := by
  rw [Finset.mem_erase, mem_inversions] at hj ⊢
  have hp := hj.2.1.reflectionPerm i.property hj.1
  have hn : P.reflectionPerm i j ≠ i.val :=
    (simple_isPos_iff P B hp i).mp (by simpa using hj.2.1)
  refine ⟨hn, hp, ?_⟩
  change ¬ B.IsPos (σ w (P.reflectionPerm i (P.reflectionPerm i j)))
  simpa using hj.2.2

/-- The inversion sets have equal cardinalities after removing the exceptional simple root. -/
theorem card_inversions_erase_mul_simple (w : W) (i : B.support) :
    ((inversions P B w).erase i.val).card =
      ((inversions P B (w * simple P B i)).erase i.val).card := by
  apply Finset.card_equiv (P.reflectionPerm i)
  intro j
  constructor
  · exact inversions_erase_transport P B w i j
  · intro hj
    have h := inversions_erase_transport P B (w * simple P B i) i _ hj
    simpa only [mul_assoc, simple_mul_self, mul_one,
      RootPairing.reflectionPerm_self] using h

/-- At the exceptional simple root, right multiplication reverses membership. -/
theorem simple_mem_inversions_mul_iff (w : W) (i : B.support) :
    i.val ∈ inversions P B (w * simple P B i) ↔ B.IsPos (σ w i) := by
  letI := P.indexNeg
  rw [mem_inversions]
  change (B.IsPos i.val ∧ ¬ B.IsPos (σ w (-i.val))) ↔ _
  rw [root_neg, RootPairing.Base.IsPos.neg_iff_not]
  simp only [B.isPos_of_mem_support i.property, true_and, not_not]

/-- A positive simple-root image adds exactly one inversion under right multiplication. -/
theorem card_inversions_mul_simple_of_isPos (w : W) (i : B.support)
    (hp : B.IsPos (σ w i)) :
    (inversions P B (w * simple P B i)).card =
      (inversions P B w).card + 1 := by
  have hn : i.val ∉ inversions P B w := by
    intro hm
    exact ((mem_inversions P B w i).mp hm).2 hp
  have hm := (simple_mem_inversions_mul_iff P B w i).mpr hp
  have hc := card_inversions_erase_mul_simple P B w i
  rw [Finset.erase_eq_of_notMem hn] at hc
  have he := Finset.card_erase_add_one hm
  omega

/-- A negative simple-root image removes exactly one inversion under right multiplication. -/
theorem card_inversions_mul_simple_of_not_isPos (w : W) (i : B.support)
    (hn : ¬ B.IsPos (σ w i)) :
    (inversions P B (w * simple P B i)).card + 1 =
      (inversions P B w).card := by
  have hm : i.val ∈ inversions P B w :=
    (mem_inversions P B w i).mpr ⟨B.isPos_of_mem_support i.property, hn⟩
  have hnm : i.val ∉ inversions P B (w * simple P B i) :=
    (simple_mem_inversions_mul_iff P B w i).not.mpr hn
  have hc := card_inversions_erase_mul_simple P B w i
  rw [Finset.erase_eq_of_notMem hnm] at hc
  have he := Finset.card_erase_add_one hm
  omega


/-- A minimal actual word counts inverse inversions, proved by deleting its first letter. -/
theorem card_inverse_inversions_of_minimal (a : List B.support)
    (hmin : ∀ b : List B.support, word P B b=word P B a → a.length≤b.length) :
    (inversions P B (word P B a)⁻¹).card=a.length := by
  induction a with
  | nil => simp
  | cons i a ih =>
    have hp := minimal_head_positive P B i a hmin
    have ht := minimal_tail P B i a hmin
    rw [word_cons,mul_inv_rev,simple_inv,
      card_inversions_mul_simple_of_isPos P B _ i hp,ih ht]
    simp

/-- The minimum actual simple-reflection length equals the inverse inversion count. -/
theorem length_eq_card_inverse_inversions (w : W) :
    length P B w=(inversions P B w⁻¹).card := by
  obtain ⟨a,ha,hl⟩ := exists_length_word P B w
  have hm : ∀ b : List B.support, word P B b=word P B a → a.length≤b.length := by
    intro b hb
    rw [hl,← ha,← hb]
    exact length_le_word P B b
  have hc := card_inverse_inversions_of_minimal P B a hm
  rw [ha] at hc
  exact hl.symm.trans hc.symm

/-- The minimum actual simple-reflection length equals the usual inversion count. -/
theorem length_eq_card_inversions (w : W) :
    length P B w=(inversions P B w).card := by
  simpa only [inv_inv,length_inv] using length_eq_card_inverse_inversions P B w⁻¹

end BGG.RootWords
