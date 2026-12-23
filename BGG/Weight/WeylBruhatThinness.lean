import BGG.Weight.WeylBruhatLifting

noncomputable section
namespace BGG.Weight
open LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "ℓ" => weylLength H Δ
local notation "S" => weylSimple H Δ


abbrev Mid (u v : (rootSystem H).weylGroup) := {x : (rootSystem H).weylGroup // WeylBruhatLE H Δ u x ∧ WeylBruhatLE H Δ x v ∧ ℓ x = ℓ u + 1}

def descendMidEquiv {u v : (rootSystem H).weylGroup} (i : Δ.support) (hu : ¬ ℓ u < ℓ (S i*u))
    (hv : ¬ ℓ v < ℓ (S i*v)) (hg : ℓ v = ℓ u + 2) :
    Mid H Δ (S i*u) (S i*v) ≃ Mid H Δ u v := by
  classical
  let s := S i
  have ss (x : (rootSystem H).weylGroup) : s*(s*x) = x := by rw [← mul_assoc, weylSimple_mul_self, one_mul]
  have lu : ℓ (s*u)+1 = ℓ u := by have := weylLength_simple_mul H Δ u i; dsimp [s]; omega
  have lv : ℓ (s*v)+1 = ℓ v := by have := weylLength_simple_mul H Δ v i; dsimp [s]; omega
  have au : ℓ (s*u) < ℓ (s*(s*u)) := by rw [ss]; omega
  have av : ℓ (s*v) < ℓ (s*(s*v)) := by rw [ss]; omega
  let f (x : (rootSystem H).weylGroup) := if x = u then s*v else s*x
  let g (y : (rootSystem H).weylGroup) := if y = s*v then u else s*y
  have fm (x : Mid H Δ (s*u) (s*v)) : WeylBruhatLE H Δ u (f x.val) ∧
      WeylBruhatLE H Δ (f x.val) v ∧ ℓ (f x.val) = ℓ u + 1 := by
    obtain ⟨x, hx, hy, hl⟩ := x
    change WeylBruhatLE H Δ u (f x) ∧ WeylBruhatLE H Δ (f x) v ∧ ℓ (f x) = ℓ u + 1
    by_cases he : x = u
    · subst x; simpa [f] using And.intro hy (And.intro (simple_desc_le H Δ i v hv) (show ℓ (s*v) = ℓ u+1 by omega))
    · have ha : ℓ x < ℓ (s*x) := by
        by_contra hn
        have h := (lifting_mixed H Δ hx i au hn).2
        change WeylBruhatLE H Δ (s*(s*u)) x at h
        rw [ss] at h
        rcases weylBruhatLE_eq_or_length_lt H Δ h with h | h
        · exact he h.symm
        · omega
      have h₁ := lifting_both_asc H Δ hx i au ha
      have h₂ := lifting_both_asc H Δ hy i ha av
      change WeylBruhatLE H Δ (s*(s*u)) (s*x) at h₁
      change WeylBruhatLE H Δ (s*x) (s*(s*v)) at h₂
      rw [ss] at h₁ h₂
      have hxlen : ℓ (s*x) = ℓ x+1 := by have := weylLength_simple_mul H Δ x i; change ℓ x < ℓ (S i*x) at ha; dsimp [s]; omega
      simpa [f, he] using And.intro h₁ (And.intro h₂ (show ℓ (s*x) = ℓ u+1 by omega))
  have gm (y : Mid H Δ u v) : WeylBruhatLE H Δ (s*u) (g y.val) ∧
      WeylBruhatLE H Δ (g y.val) (s*v) ∧ ℓ (g y.val) = ℓ (s*u) + 1 := by
    obtain ⟨y, hx, hy, hl⟩ := y
    change WeylBruhatLE H Δ (s*u) (g y) ∧ WeylBruhatLE H Δ (g y) (s*v) ∧ ℓ (g y) = ℓ (s*u)+1
    by_cases he : y = s*v
    · subst y; simpa [g] using And.intro (simple_desc_le H Δ i u hu) (And.intro hx lu.symm)
    · have hn : ¬ ℓ y < ℓ (s*y) := by
        intro ha
        rcases weylBruhatLE_eq_or_length_lt H Δ (lifting_mixed H Δ hy i ha hv).1 with h | h
        · exact he h
        · change ℓ y < ℓ (s*v) at h; change ℓ y = ℓ u + 1 at hl; exact (Nat.not_lt_of_ge (show ℓ (s*v) ≤ ℓ y by omega)) h
      have h₁ := lifting_both_desc H Δ hx i hu hn
      have h₂ := lifting_both_desc H Δ hy i hn hv
      have hyl : ℓ (s*y)+1 = ℓ y := by have := weylLength_simple_mul H Δ y i; change ¬ ℓ y < ℓ (S i*y) at hn; dsimp [s]; omega
      simpa [g, he] using And.intro h₁ (And.intro h₂ (show ℓ (s*y) = ℓ (s*u)+1 by omega))
  refine ⟨fun x => ⟨f x.val, fm x⟩, fun y => ⟨g y.val, gm y⟩, ?_, ?_⟩
  · rintro ⟨x, hx, hy, hl⟩
    apply Subtype.ext
    change g (f x) = x
    by_cases he : x = u
    · simp [f,g,he]
    · have hxv : x ≠ v := by intro h; subst x; omega
      simp [f,g,he,hxv,ss]
  · rintro ⟨y, hx, hy, hl⟩
    apply Subtype.ext
    change f (g y) = y
    by_cases he : y = s*v
    · simp [f,g,he]
    · have hne : s*y ≠ u := by
        intro h
        have hyu : y = s*u := (ss y).symm.trans (congrArg (fun a => s*a) h)
        rw [hyu] at hl
        omega
      simp [f,g,he,hne,ss]

theorem rank_two_thin {u v : (rootSystem H).weylGroup} (h : WeylBruhatLE H Δ u v) (hg : ℓ v = ℓ u+2) :
    Nat.card (Mid H Δ u v) = 2 := by
  classical
  generalize hd : ℓ v = d
  induction d using Nat.strong_induction_on generalizing u v with
  | h d ih =>
    have hv : v ≠ 1 := by intro he; subst v; simp at hd hg
    obtain ⟨i,hi⟩ := exists_weylLength_left_descent H Δ v hv
    have hv' := not_lt_of_ge (le_of_lt hi)
    by_cases hu : ℓ u < ℓ (S i*u)
    · obtain ⟨hne,hh⟩ := mixed_gap_two H Δ h i hu hv' hg
      let T : Set (rootSystem H).weylGroup := {x | WeylBruhatLE H Δ u x ∧ WeylBruhatLE H Δ x v ∧ ℓ x = ℓ u+1}
      have he : T = {S i*u, S i*v} := by ext x; exact hh x
      change T.ncard = 2
      rw [he, Set.ncard_pair hne]
    · have hn := lifting_both_desc H Δ h i hu hv'
      have hlo := weylLength_simple_mul H Δ u i
      have hhi := weylLength_simple_mul H Δ v i
      rw [← Nat.card_congr (descendMidEquiv H Δ i hu hv' hg)]
      exact ih _ (by omega) hn (by omega) rfl

end BGG.Weight
