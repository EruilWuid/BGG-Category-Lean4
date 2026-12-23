import Mathlib.Tactic

/-! The elementary properties of the right simple-reflection matching
needed for incidence signs and contraction of the parabolic resolution. -/
set_option Elab.async false
noncomputable section
namespace BGG.BruhatMatching
open scoped Classical
variable {V K : Type*} [Field K] {h : V → ℕ} {E : V → V → Prop}
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

structure Matching (h : V → ℕ) (E : V → V → Prop) where
  pair : V → V
  invol : Function.Involutive pair
  height : ∀ {x y}, E x y → h y = h x + 1
  adjacent : ∀ x, E x (pair x) ∨ E (pair x) x
  mixed : ∀ {x y}, E x (pair x) → E (pair y) y → E x y → y = pair x
  descend : ∀ {x y}, E (pair x) x → E (pair y) y → (E x y ↔ E (pair x) (pair y))

variable (m : Matching h E)
local notation "t" => Matching.pair m

def up (x : V) : Prop := E x (t x)

def down (x : V) : Prop := E (t x) x

theorem up_not_down {x : V} (hx : up m x) : ¬down m x := by
  intro hn
  have h1 := m.height hx
  have h2 := m.height hn
  omega

theorem up_or_down (x : V) : up m x ∨ down m x := m.adjacent x

theorem up_paired {x : V} (hx : down m x) : up m (t x) := by
  rw [up,m.invol x]
  exact hx

theorem down_paired {x : V} (hx : up m x) : down m (t x) := by
  rw [down,m.invol x]
  exact hx

include m in
theorem edge_height {x y : V} (e : E x y) : h y = h x + 1 := m.height e

/-- Entry signs before truncating to the columns of a given height. -/
def Signed (e : Prop) (a : K) : Prop := (e → a = 1 ∨ a = -1) ∧ (¬e → a = 0)

theorem signed_ne_zero {e : Prop} {a : K} (ha : Signed e a) : a ≠ 0 ↔ e := by
  constructor
  · intro hn; exact of_not_not fun he => hn (ha.2 he)
  · intro he
    rcases ha.1 he with rfl|rfl <;> simp

theorem signed_sq {e : Prop} {a : K} (ha : Signed e a) (he : e) : a*a = 1 := by
  rcases ha.1 he with rfl|rfl <;> simp

def Incidence (h : V → ℕ) (E : V → V → Prop) (N : ℕ) (s : V → V → K) : Prop :=
  ∀ x y, Signed (E x y ∧ h y ≤ N) (s x y)

def SquareZero [Fintype V] (s : V → V → K) : Prop :=
  ∀ x y, ∑ z, s x z * s z y = 0

/-- An additional column ending at a descending label. -/
def column (s : V → V → K) (y x : V) : K :=
  if x = t y then 1 else if down m x then -(s (t x) x * s (t x) (t y)) else 0

theorem column_pair (s : V → V → K) (y : V) : column m s y (t y) = 1 :=
  ite_eq_left rfl

theorem column_down (s : V → V → K) {y x : V} (hy : down m y) (hx : down m x) :
    column m s y x = -(s (t x) x * s (t x) (t y)) := by
  have hn : x ≠ t y := fun he => up_not_down m (up_paired m hy) (he ▸ hx)
  rw [column,ite_eq_right hn,ite_eq_left hx]

theorem column_signed {s : V → V → K} {N : ℕ} (hs : Incidence h E N s)
    {y : V} (hy : down m y) (hn : h y = N+1) (x : V) :
    Signed (E x y) (column m s y x) := by
  have hty := m.height hy
  by_cases he : x = t y
  · subst x
    exact ⟨fun _ => Or.inl (column_pair m s _),fun h' => (h' hy).elim⟩
  rcases up_or_down m x with hx|hx
  · have hm : ¬ E x y := fun hxy => he (by rw [m.mixed hx hy hxy,m.invol x])
    exact ⟨fun hxy => (hm hxy).elim,fun _ => by rw [column,ite_eq_right he,ite_eq_right (up_not_down m hx)]⟩
  rw [column_down m s hy hx]
  constructor
  · intro hxy
    have h₁ := (hs (t x) x).1 ⟨hx,by have := m.height hxy;omega⟩
    have h₂ := (hs (t x) (t y)).1 ⟨(m.descend hx hy).mp hxy,by omega⟩
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> simp [h₁,h₂]
  · intro hxy
    rw [(hs (t x) (t y)).2 fun h' => hxy ((m.descend hx hy).mpr h'.1),mul_zero,neg_zero]

end BGG.BruhatMatching
