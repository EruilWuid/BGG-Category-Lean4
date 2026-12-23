import BGG.Enveloping.PBW.Confluence

namespace BGG.PBW
open Module
variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] {n : ℕ}

/-- Independent linear insertions commute. -/
theorem insertLetter_double (b : Basis (Fin n) R L) (f : List (Fin n) → M)
    (p m q : List (Fin n)) (x y : L) :
    (∑ i : Fin n, b.repr x i • insertLetter b f (p ++ i :: m) q y) =
      ∑ j : Fin n, b.repr y j • insertLetter b f p (m ++ j :: q) x := by
  simp only [insertLetter_eq_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [List.append_assoc, List.cons_append, mul_comm]

/-- Disjoint-redex diamond in an arbitrary target module, from lower-word relations. -/
theorem disjoint_diamond (b : Basis (Fin n) R L) (f : List (Fin n) → M)
    (p m q : List (Fin n)) (i j k l : Fin n)
    (h₁ : f (p ++ j :: i :: (m ++ k :: l :: q)) =
      f (p ++ j :: i :: (m ++ l :: k :: q)) +
        insertLetter b f (p ++ j :: i :: m) q ⁅b k, b l⁆)
    (h₂ : f (p ++ i :: j :: (m ++ l :: k :: q)) =
      f (p ++ j :: i :: (m ++ l :: k :: q)) +
        insertLetter b f p (m ++ l :: k :: q) ⁅b i, b j⁆)
    (hleft : ∀ t, f (p ++ i :: j :: (m ++ t :: q)) =
      f (p ++ j :: i :: (m ++ t :: q)) +
        insertLetter b f p (m ++ t :: q) ⁅b i, b j⁆)
    (hright : ∀ t, f (p ++ t :: (m ++ k :: l :: q)) =
      f (p ++ t :: (m ++ l :: k :: q)) +
        insertLetter b f (p ++ t :: m) q ⁅b k, b l⁆) :
    f (p ++ j :: i :: (m ++ k :: l :: q)) +
        insertLetter b f p (m ++ k :: l :: q) ⁅b i, b j⁆ =
      f (p ++ i :: j :: (m ++ l :: k :: q)) +
        insertLetter b f (p ++ i :: j :: m) q ⁅b k, b l⁆ := by
  have ha : insertLetter b f p (m ++ k :: l :: q) ⁅b i, b j⁆ =
      insertLetter b f p (m ++ l :: k :: q) ⁅b i, b j⁆ +
        ∑ t : Fin n, b.repr ⁅b i, b j⁆ t •
          insertLetter b f (p ++ t :: m) q ⁅b k, b l⁆ := by
    rw [insertLetter_eq_sum, insertLetter_eq_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [hright, smul_add]
  have hb : insertLetter b f (p ++ i :: j :: m) q ⁅b k, b l⁆ =
      insertLetter b f (p ++ j :: i :: m) q ⁅b k, b l⁆ +
        ∑ t : Fin n, b.repr ⁅b k, b l⁆ t •
          insertLetter b f p (m ++ t :: q) ⁅b i, b j⁆ := by
    rw [insertLetter_eq_sum, insertLetter_eq_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    simp only [List.append_assoc, List.cons_append]
    rw [hleft, smul_add]
  rw [h₁, h₂, ha, hb, insertLetter_double]
  abel
end BGG.PBW
