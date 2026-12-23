import BGG.Weight.WeylDihedralWords
import BGG.Weight.WeylCoxeterPresentation
import BGG.Weight.WeylBruhat

noncomputable section
namespace BGG.WeylDihedralReduced
open Module LieAlgebra.IsKilling BGG.Weight BGG.WeylCoxeterPresentation BGG.WeylDihedralWords
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "A" => CoxeterSystem.alternatingWord
local notation "π" => weylWord H Δ
local notation "s" => weylSimple H Δ

theorem alternating_product (i j : Δ.support) (n : ℕ) :
    π (A i j n) = (if Even n then 1 else s j) * (s i * s j)^(n/2) := by
  have h := congrArg (toWeyl H Δ) ((matrix H Δ).toCoxeterSystem.prod_alternatingWord_eq_mul_pow i j n)
  by_cases he : Even n <;> simpa only [toWeyl_word,he,if_true,if_false,map_mul,map_pow,
    map_one,toWeyl_simple] using h

theorem alternating_letters {i j : Δ.support} (n : ℕ) {x : Δ.support} (hx : x ∈ A i j n) :
    x = i ∨ x = j := by
  induction n generalizing i j with
  | zero => simp [CoxeterSystem.alternatingWord] at hx
  | succ n ih =>
    rw [CoxeterSystem.alternatingWord_succ,List.concat_eq_append] at hx
    rcases List.mem_append.mp hx with h | h
    · exact (ih h).symm
    · exact Or.inr (List.mem_singleton.mp h)

theorem snoc_alternating (i j a : Δ.support) (n : ℕ) (ha : a=i ∨ a=j) :
    ∃ k ≤ n+1, π (A i j n)*s a = π (A i j k) ∨ π (A i j n)*s a = π (A j i k) := by
  rcases ha with rfl | rfl
  · refine ⟨n+1,le_rfl,Or.inr ?_⟩
    simp [CoxeterSystem.alternatingWord_succ,List.concat_eq_append]
  · cases n with
    | zero => exact ⟨1,le_rfl,Or.inl (by simp [CoxeterSystem.alternatingWord,List.concat_eq_append])⟩
    | succ n =>
      refine ⟨n,by omega,Or.inr ?_⟩
      simp [CoxeterSystem.alternatingWord_succ,List.concat_eq_append,mul_assoc]

theorem normalize (i j : Δ.support) (w : List Δ.support) (hw : ∀ x ∈ w, x=i ∨ x=j) :
    ∃ k ≤ w.length, π w = π (A i j k) ∨ π w = π (A j i k) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨0,le_rfl,Or.inl rfl⟩
  | append_singleton w a ih =>
    obtain ⟨k,hk,h⟩ := ih (fun x hx => hw x (List.mem_append_left _ hx))
    have ha := hw a (by simp)
    rw [weylWord_append]; simp only [weylWord_cons,weylWord_nil,mul_one,List.length_append,List.length_singleton]
    rcases h with h | h
    · obtain ⟨l,hl,he⟩ := snoc_alternating H Δ i j a k ha
      exact ⟨l,by omega,by rwa [h]⟩
    · obtain ⟨l,hl,he⟩ := snoc_alternating H Δ j i a k ha.symm
      exact ⟨l,by omega,by rw [h]; exact he.symm⟩

theorem alternating_reduced (i j : Δ.support) (n : ℕ) (hn : n ≤ orderOf (s i*s j)) :
    WeylReduced H Δ (A i j n) := by
  obtain ⟨b,hb,hr,he⟩ := exists_weylReduced_sublist H Δ (A i j n)
  have hl : b.length ≤ n := by simpa only [CoxeterSystem.length_alternatingWord] using hb.length_le
  have hbl : π b = π (A i j n) := he
  have hred : weylLength H Δ (π (A i j n)) = b.length := by rw [← he]; exact hr
  change weylLength H Δ (π (A i j n)) = (A i j n).length
  rw [hred,CoxeterSystem.length_alternatingWord]
  by_contra hne
  obtain ⟨k,hk,heq⟩ := normalize H Δ i j b (fun x hx => alternating_letters H Δ n (hb.subset hx))
  have hpar : n % 2 = k % 2 := by
    rcases heq with h | h
    all_goals
      have hp := congrArg (fun x => weylLength H Δ x % 2) (he.symm.trans h)
      simpa only [word_parity,CoxeterSystem.length_alternatingWord] using hp
  have hsmall : k < n := by omega
  rw [he] at heq
  have hpow {a b : ℕ} (ha : a < orderOf (s i*s j)) (hb' : b < orderOf (s i*s j))
      (h : (s i*s j)^a = (s i*s j)^b) : a = b := pow_injOn_Iio_orderOf ha hb' h
  by_cases hEven : Even n
  · have heven : Even k := by rw [Nat.even_iff] at hEven ⊢; omega
    simp only [alternating_product,hEven,heven,if_true,one_mul] at heq
    rcases heq with h | h
    · have := hpow (by omega) (by omega) h; omega
    · exact opposite_even_ne (s i) (s j) (weylSimple_inv H Δ i) (weylSimple_inv H Δ j)
        (by rw [Nat.even_iff] at hEven; omega) (by omega) h
  · have hodd : ¬Even k := by rw [Nat.even_iff] at hEven ⊢; omega
    simp only [alternating_product,hEven,hodd,if_false] at heq
    rcases heq with h | h
    · have := hpow (by omega) (by omega) (mul_left_cancel h); omega
    · exact opposite_odd_ne (s i) (s j) (weylSimple_inv H Δ i) (weylSimple_inv H Δ j)
        (by rw [Nat.even_iff] at hEven; omega) (by rw [Nat.even_iff] at hEven; omega) h

end BGG.WeylDihedralReduced
