import BGG.Enveloping.PBW.Disjoint
import BGG.Enveloping.PBW.RedexCompare

namespace BGG.PBW
open Module
variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] {n : ℕ}

/-- The exchange equation at a specified adjacent pair. -/
def SwapEquation (b : Basis (Fin n) R L) (f : List (Fin n) → M)
    (p q : List (Fin n)) (i j : Fin n) : Prop :=
  f (p ++ i :: j :: q) = f (p ++ j :: i :: q) + insertLetter b f p q ⁅b i, b j⁆

/-- Precisely the induction hypothesis available below a word. -/
def ExchangesBelow (b : Basis (Fin n) R L) (f : List (Fin n) → M) (w : List (Fin n)) : Prop :=
  ∀ p q i j, j < i → List.Shortlex (· < ·) (p ++ i :: j :: q) w →
    SwapEquation b f p q i j

/-- In shorter words both orientations follow from the decreasing orientation. -/
theorem exchange_of_shorter (b : Basis (Fin n) R L) (f : List (Fin n) → M)
    {w : List (Fin n)} (h : ExchangesBelow b f w) (p q : List (Fin n)) (i j : Fin n)
    (hlen : (p ++ i :: j :: q).length < w.length) : SwapEquation b f p q i j := by
  classical
  rcases lt_trichotomy j i with hij | hij | hij
  · exact h p q i j hij (List.Shortlex.of_length_lt hlen)
  · subst j
    simp [SwapEquation]
  · have he := h p q j i hij (List.Shortlex.of_length_lt (by simpa using hlen))
    change f _ = f _ + _ at he ⊢
    have hn : insertLetter b f p q ⁅b i, b j⁆ = -insertLetter b f p q ⁅b j, b i⁆ := by
      rw [← lie_skew (x := b i) (y := b j), map_neg]
    rw [hn, he]
    simp

/-- The overlap diamond with every local premise discharged by the shortlex induction hypothesis. -/
theorem overlap_below (b : Basis (Fin n) R L) (f : List (Fin n) → M)
    (p q : List (Fin n)) (x y z : Fin n) (hyx : y < x) (hzy : z < y)
    (h : ExchangesBelow b f (p ++ x :: y :: z :: q)) :
    f (p ++ y :: x :: z :: q) + insertLetter b f p (z :: q) ⁅b x, b y⁆ =
      f (p ++ x :: z :: y :: q) + insertLetter b f (p ++ [x]) q ⁅b y, b z⁆ := by
  apply overlap_diamond b f p q x y z
  · intro i j
    exact exchange_of_shorter b f h p q i j (by simp)
  · have hb : List.Shortlex (· < ·) (p ++ y :: x :: z :: q) (p ++ x :: y :: z :: q) :=
      (List.Shortlex.of_lex (by simp) (List.Lex.rel hyx)).append_left p
    simpa only [SwapEquation, List.append_assoc, List.singleton_append] using
      h (p ++ [y]) q x z (lt_trans hzy hyx) (by simpa only [List.append_assoc, List.singleton_append] using hb)
  · have hb : List.Shortlex (· < ·) (p ++ y :: z :: x :: q) (p ++ x :: y :: z :: q) :=
      (List.Shortlex.of_lex (by simp) (List.Lex.rel hyx)).append_left p
    exact h p (x :: q) y z hzy hb
  · have hb : List.Shortlex (· < ·) (p ++ x :: z :: y :: q) (p ++ x :: y :: z :: q) :=
      (List.Shortlex.of_lex (by simp) (List.Lex.cons (List.Lex.rel hzy))).append_left p
    exact h p (y :: q) x z (lt_trans hzy hyx) hb
  · have hb : List.Shortlex (· < ·) (p ++ z :: x :: y :: q) (p ++ x :: y :: z :: q) :=
      (List.Shortlex.of_lex (by simp) (List.Lex.rel (lt_trans hzy hyx))).append_left p
    simpa only [SwapEquation, List.append_assoc, List.singleton_append] using
      h (p ++ [z]) q x y hyx (by simpa only [List.append_assoc, List.singleton_append] using hb)

/-- The disjoint diamond with every local premise supplied by smaller-word exchanges. -/
theorem disjoint_below (b : Basis (Fin n) R L) (f : List (Fin n) → M)
    (p m q : List (Fin n)) (i j k l : Fin n) (hji : j < i) (hlk : l < k)
    (h : ExchangesBelow b f (p ++ i :: j :: (m ++ k :: l :: q))) :
    f (p ++ j :: i :: (m ++ k :: l :: q)) +
        insertLetter b f p (m ++ k :: l :: q) ⁅b i, b j⁆ =
      f (p ++ i :: j :: (m ++ l :: k :: q)) +
        insertLetter b f (p ++ i :: j :: m) q ⁅b k, b l⁆ := by
  apply disjoint_diamond b f p m q i j k l
  · have hb : List.Shortlex (· < ·) (p ++ j :: i :: (m ++ k :: l :: q))
        (p ++ i :: j :: (m ++ k :: l :: q)) :=
      (List.Shortlex.of_lex (by simp) (List.Lex.rel hji)).append_left p
    simpa only [SwapEquation, List.append_assoc, List.cons_append] using
      h (p ++ j :: i :: m) q k l hlk (by simpa only [List.append_assoc, List.cons_append] using hb)
  · have hb : List.Shortlex (· < ·) ((p ++ i :: j :: m) ++ l :: k :: q)
        ((p ++ i :: j :: m) ++ k :: l :: q) :=
      (List.Shortlex.of_lex (by simp) (List.Lex.rel hlk)).append_left _
    exact h p (m ++ l :: k :: q) i j hji (by simpa only [List.append_assoc, List.cons_append] using hb)
  · intro t
    exact exchange_of_shorter b f h p (m ++ t :: q) i j (by simp [List.length_append])
  · intro t
    simpa only [SwapEquation, List.append_assoc, List.cons_append] using
      exchange_of_shorter b f h (p ++ t :: m) q k l (by simp [List.length_append])


/-- Any two inverted adjacent reductions agree once all smaller words satisfy their relations. -/
theorem redex_values_eq (b : Basis (Fin n) R L) (f : List (Fin n) → M)
    (p q p' q' : List (Fin n)) (i j k l : Fin n) (hji : j < i) (hlk : l < k)
    (he : p ++ i :: j :: q = p' ++ k :: l :: q')
    (h : ExchangesBelow b f (p ++ i :: j :: q)) :
    f (p ++ j :: i :: q) + insertLetter b f p q ⁅b i, b j⁆ =
      f (p' ++ l :: k :: q') + insertLetter b f p' q' ⁅b k, b l⁆ := by
  rcases redex_compare he with hsame | hover | hdisj | hover | hdisj
  · rcases hsame with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  · rcases hover with ⟨hp, hk, hq⟩
    subst p'
    subst k
    subst q
    simpa only [List.append_assoc, List.singleton_append] using
      overlap_below b f p q' i j l hji hlk h
  · rcases hdisj with ⟨m, rfl, rfl⟩
    simpa only [List.append_assoc, List.cons_append] using
      disjoint_below b f p m q' i j k l hji hlk h
  · rcases hover with ⟨hp, hi, hq⟩
    subst p
    subst i
    subst q'
    have hh : ExchangesBelow b f (p' ++ k :: l :: j :: q) := by
      simpa only [List.append_assoc, List.singleton_append] using h
    simpa only [List.append_assoc, List.singleton_append] using
      (overlap_below b f p' q k l j hlk hji hh).symm
  · rcases hdisj with ⟨m, rfl, rfl⟩
    have hh : ExchangesBelow b f (p' ++ k :: l :: (m ++ i :: j :: q)) := by
      simpa only [List.append_assoc, List.cons_append] using h
    simpa only [List.append_assoc, List.cons_append] using
      (disjoint_below b f p' m q k l i j hlk hji hh).symm

/-- A word containing an inverted adjacent pair cannot be sorted. -/
theorem Redex.not_sorted {w : List (Fin n)} (r : Redex w) : ¬w.SortedLE := by
  intro hs
  have h : (r.pre ++ r.high :: r.low :: r.post).SortedLE := r.eq_word ▸ hs
  have ht := (List.sortedLE_append.mp h).2.1
  have hp := List.sortedLE_cons.mp ht
  have hh : r.high ≤ r.low := hp.1 r.low (by simp)
  exact (not_le.mpr r.inversion) hh

/-- The chosen normalizer respects every decreasing redex, proved by shortlex induction. -/
theorem normalForm_redex (b : Basis (Fin n) R L) (w : List (Fin n)) (r : Redex w) :
    normalForm b w = normalForm b (r.pre ++ r.low :: r.high :: r.post) +
      insertLetter b (normalForm b) r.pre r.post ⁅b r.high, b r.low⁆ := by
  classical
  induction w using (wordOrder_wf n).induction with
  | h w ih =>
    have hs := r.not_sorted
    let s := Classical.choice (exists_redex w hs)
    have hbelow : ExchangesBelow b (normalForm b) w := by
      intro p q i j hij hlt
      let t : Redex (p ++ i :: j :: q) := ⟨p, q, i, j, hij, rfl⟩
      exact ih _ hlt t
    have he := redex_values_eq b (normalForm b) s.pre s.post r.pre r.post
      s.high s.low r.high r.low s.inversion r.inversion
      (s.eq_word.symm.trans r.eq_word) (by simpa only [← s.eq_word] using hbelow)
    rw [normalForm_eq]
    simp only [normalFormStep, dite_eq_right hs]
    change normalForm b (s.pre ++ s.low :: s.high :: s.post) +
      ∑ i : Fin n, b.repr ⁅b s.high, b s.low⁆ i • normalForm b (s.pre ++ i :: s.post) = _
    rw [← insertLetter_eq_sum]
    exact he

/-- Full context compatibility of the normal form, with no confluence assumption. -/
theorem normalForm_context_relation (b : Basis (Fin n) R L)
    (p q : List (Fin n)) (i j : Fin n) :
    normalForm b (p ++ i :: j :: q) = normalForm b (p ++ j :: i :: q) +
      ∑ k : Fin n, b.repr ⁅b i, b j⁆ k • normalForm b (p ++ k :: q) := by
  classical
  have hswap (i j : Fin n) (hij : j < i) :
      SwapEquation b (normalForm b) p q i j :=
    normalForm_redex b _ ⟨p, q, i, j, hij, rfl⟩
  rw [← insertLetter_eq_sum]
  rcases lt_trichotomy j i with hij | hij | hij
  · exact hswap i j hij
  · subst j
    simp
  · have he := hswap j i hij
    change normalForm b _ = normalForm b _ + _ at he
    have hn : insertLetter b (normalForm b) p q ⁅b i, b j⁆ =
        -insertLetter b (normalForm b) p q ⁅b j, b i⁆ := by
      rw [← lie_skew (x := b i) (y := b j), map_neg]
    rw [hn, he]
    simp
end BGG.PBW

