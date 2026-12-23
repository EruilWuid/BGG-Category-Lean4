import BGG.Weight.RationalWeylWallSign
import BGG.Weight.RootPairingLength

/-! A Weyl fiber over a closed-chamber point is maximized by the wall descents. -/
noncomputable section
namespace BGG.Weight.RationalWeylWallLength
open BGG.RootWords BGG.Weight.RationalWeylDistance BGG.Weight.RationalWeylStabilizer BGG.Weight.RationalWeylWallSign

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N)
  [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic] (B : P.Base)
set_option maxHeartbeats 1200000

theorem word_fixes_of_zero_walls (x : M) (a : List B.support)
    (ha : ∀ i ∈ a, P.coroot' i x = 0) : word P B a • x = x := by
  induction a with
  | nil => simp
  | cons i a ih =>
    rw [word_cons,mul_smul,ih (fun j hj => ha j (List.mem_cons_of_mem _ hj))]
    change P.reflection i x = x
    rw [P.reflection_apply,ha i List.mem_cons_self,zero_smul,sub_zero]

/-- Appending a minimal word in the wall generators successively removes inversions. -/
theorem length_mul_wall_word (x : M) (hx : Closed P B x) (w : P.weylGroup)
    (hw : ∀ i : B.support, P.coroot' i x = 0 → ¬ B.IsPos (P.weylGroupToPerm w i))
    (a : List B.support) (ha : ∀ i ∈ a, P.coroot' i x = 0)
    (hmin : ∀ b : List B.support, word P B b = word P B a → a.length ≤ b.length) :
    length P B (w * word P B a) + a.length = length P B w := by
  induction a using List.reverseRecOn with
  | nil => simp
  | append_singleton a i ih =>
    have hprefix : ∀ j ∈ a, P.coroot' j x = 0 := fun j hj => ha j (List.mem_append_left _ hj)
    have hminPrefix : ∀ b : List B.support, word P B b = word P B a → a.length ≤ b.length := by
      intro b hb
      have hh := hmin (b ++ [i]) (by rw [word_append,word_append,hb])
      simpa only [List.length_append,List.length_singleton,Nat.add_le_add_iff_right] using hh
    have hrev : (a++[i]).reverse = i :: a.reverse := by simp
    have hminRev : ∀ b : List B.support, word P B b = word P B (i :: a.reverse) →
        (i :: a.reverse).length ≤ b.length := by
      intro b hb
      have hh := hmin b.reverse (by rw [word_reverse,hb,← hrev,word_reverse,inv_inv])
      simpa only [← hrev,List.length_reverse] using hh
    have hpos := minimal_head_positive P B i a.reverse hminRev
    rw [word_reverse,inv_inv] at hpos
    let p := word P B a
    have hfix : p • x = x := word_fixes_of_zero_walls P B x a hprefix
    have hfixInv : p⁻¹ • x = x := by
      calc
        p⁻¹ • x = p⁻¹ • (p • x) := by rw [hfix]
        _ = x := inv_smul_smul p x
    have hcor := coroot_smul P p⁻¹ x i
    rw [hfixInv,inv_inv] at hcor
    have hz : P.coroot' (P.weylGroupToPerm p i) x = 0 :=
      hcor.symm.trans (ha i (by simp))
    have hn := image_negative_of_root_zero P B x hx w hw hpos hz
    have hn' : ¬ B.IsPos (P.weylGroupToPerm (w*p) i) := by
      simpa only [map_mul,Equiv.Perm.mul_apply] using hn
    have hdec := card_inversions_mul_simple_of_not_isPos P B (w*p) i hn'
    rw [← length_eq_card_inversions, ← length_eq_card_inversions] at hdec
    have hlen := ih hprefix hminPrefix
    change length P B (w*p) + a.length = length P B w at hlen
    rw [word_append,word_cons,word_nil,mul_one,← mul_assoc,List.length_append,List.length_singleton]
    change length P B (w*p*simple P B i) + (a.length+1) = length P B w
    omega

/-- The absence of a right ascent through a zero wall characterizes maximum
length in a fiber over a point of the closed chamber. -/
theorem length_maximal_iff_wall_descents (x : M) (hx : Closed P B x) (w : P.weylGroup) :
    (∀ v : P.weylGroup, v • x = w • x → length P B v ≤ length P B w) ↔
      ∀ i : B.support, P.coroot' i x = 0 → ¬ B.IsPos (P.weylGroupToPerm w i) := by
  constructor
  · intro h i hi hp
    have hf : (w * simple P B i) • x = w • x := by
      rw [mul_smul]
      have hs : simple P B i • x = x := by
        simpa only [word_cons,word_nil,mul_one] using (word_fixes_of_zero_walls P B x [i] (by simpa using hi))
      rw [hs]
    have hle := h _ hf
    have hinc := card_inversions_mul_simple_of_isPos P B w i hp
    rw [← length_eq_card_inversions, ← length_eq_card_inversions] at hinc
    omega
  · intro h v hv
    let u := w⁻¹ * v
    have hu : u • x = x := by
      change (w⁻¹ * v) • x = x
      rw [mul_smul,hv,inv_smul_smul]
    obtain ⟨a,ha,hmin⟩ := exists_minimal_word P B u
    have hfix : word P B a • x = x := by simpa only [ha] using hu
    have hmin' : ∀ b : List B.support, word P B b = word P B a → a.length ≤ b.length := by
      intro b hb
      exact hmin b (hb.trans ha)
    have hwall := minimal_word_uses_zero_walls P B x hx a hmin' hfix
    have hlen := length_mul_wall_word P B x hx w h a hwall hmin'
    rw [ha,show w*u=v by dsimp [u]; group] at hlen
    omega

end BGG.Weight.RationalWeylWallLength
