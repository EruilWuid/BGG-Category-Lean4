import BGG.Weight.ParabolicMatching

/-! Every nonidentity label has a parabolic descent. Consequently
the matching construction supplies honest incidence signs for any
standard parabolic subgroup, also of a proper integral subsystem. -/
set_option Elab.async false
noncomputable section
namespace BGG.RootWords.Parabolic
open Module
open scoped Classical
variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [P.IsCrystallographic] [P.IsReduced]
  [Fintype ι] (B : P.Base)
local notation "W" => RootPairing.weylGroup P
local notation "σ" => RootPairing.weylGroupToPerm P
local notation "s" => simple P B
local notation "t" => RootPairing.weylGroup.ofIdx P
local notation "ℓ" => length P B
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable (I : Finset B.support)
local notation "WI" => subgroup P B I
local notation "sI" => generator P B I
local notation "ht" => rank P B I

local notation "edge" => Cover P B I
local notation "step" => Step P B I
local notation "below" => Below P B I


theorem rank_one : ht 1 = 0 := length_one P B

theorem rank_zero (w : WI) (hw : ht w = 0) : w = 1 :=
  Subtype.ext (length_zero P B _ hw)

theorem descent (w : WI) (hw : 0 < ht w) : ∃ i : I, edge (w*sI i) w := by
  obtain ⟨a,ha,he,hl⟩ := reduced_word P B I w⁻¹
  rw [Subgroup.coe_inv] at he
  rw [rank,Subgroup.coe_inv,length_inv] at hl
  cases a with
  | nil =>
    change 0 < ℓ w.val at hw
    rw [← hl] at hw
    exact (Nat.lt_irrefl _ hw).elim
  | cons i a =>
    let j : I := ⟨i,ha i List.mem_cons_self⟩
    refine ⟨j,(pair_cases P B I w j).resolve_left ?_⟩
    intro hu
    have hr : (w*sI j).val = word P B a.reverse := by
      have ht' := congrArg Inv.inv he
      rw [word_cons,mul_inv_rev,simple_inv,inv_inv] at ht'
      change w.val * s i = _
      rw [← ht',mul_assoc,simple_mul_self,mul_one,word_reverse]
    have hb : ht (w*sI j) ≤ a.length := by
      rw [rank,hr]
      simpa only [List.length_reverse] using length_le_word P B a.reverse
    have hh := hu.2
    change (i::a).length = ht w at hl
    rw [List.length_cons] at hl
    omega

theorem one_below (w : WI) : below 1 w := by
  suffices ∀ n : ℕ, ∀ x : WI, ht x = n → below 1 x from this _ w rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [rank_zero P B I x hx]
    exact .refl
  | succ n ih =>
    intro x hx
    obtain ⟨i,hi⟩ := descent P B I x (by omega)
    have hh := hi.2
    exact .tail (ih (x*sI i) (by omega)) hi.1

theorem incidence (k : Type*) [Field k] :
    ∃ a : WI → WI → k, (∀ x y, BruhatMatching.Signed (edge x y) (a x y)) ∧
      BruhatMatching.SquareZero a := by
  apply BruhatMatching.exists_signs (h:=ht) (E:=edge) (fun e => e.2) _ k
  intro y hy
  obtain ⟨i,hi⟩ := descent P B I y hy
  exact ⟨matching P B I i,hi⟩

end BGG.RootWords.Parabolic
