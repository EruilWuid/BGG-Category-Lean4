import BGG.Lie.PolynomialKoszulExteriorBasis
import Mathlib.Order.Interval.Finset.Fin

noncomputable section
namespace BGG.PolynomialKoszulFiber
open scoped Classical

/-- Coefficient array of a single face. -/
def point (R : Type*) [CommRing R] {n : ℕ} (s : Face n) (t : Face n) : R :=
  if t = s then 1 else 0

/-- Drop one specified active variable from a face. -/
def dropBit : {n : ℕ} → Face n → Fin n → Face n
  | 0, _, i => Fin.elim0 i
  | _+1, (b,t), i => Fin.cases (false,t) (fun j => (b,dropBit t j)) i

/-- Number of occupied positions strictly before a specified variable. -/
def before : {n : ℕ} → Face n → Fin n → ℕ
  | 0, _, i => Fin.elim0 i
  | _+1, (b,t), i => Fin.cases 0 (fun j => before t j + if b then 1 else 0) i

theorem bit_dropBit {n : ℕ} (s : Face n) (i : Fin n) :
    bit (dropBit s i) = Function.update (bit s) i false := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨b,t⟩ := s
    refine Fin.cases ?_ (fun j => ?_) i
    · funext k
      refine Fin.cases (by simp [bit,dropBit]) (fun l => ?_) k
      simp [bit,dropBit,Function.update_of_ne]
    · funext k
      refine Fin.cases (by rw [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j))]; rfl) (fun l => ?_) k
      have h := congrFun (ih t j) l
      by_cases he : l = j <;> simp_all [bit,dropBit,Function.update_of_ne]

theorem dropBit_ne {n : ℕ} {s : Face n} {i : Fin n} (hi : bit s i = true) :
    dropBit s i ≠ s := by
  intro h
  have hx := congrFun (bit_dropBit s i) i
  rw [h, Function.update_self, hi] at hx
  contradiction

variable (R : Type*) [CommRing R]

/-- The boundary coefficient of a specific deletion is its signed incidence number. -/
theorem boundary_point_deleted {n : ℕ} (s : Face n) (i : Fin n) (hi : bit s i = true) :
    boundary R n (point R s) (dropBit s i) = (-1 : R) ^ before s i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨b,t⟩ := s
    refine Fin.cases (motive := fun i => bit (b,t) i = true →
      boundary R (n+1) (point R (n := n+1) (b,t)) (dropBit (b,t) i) = (-1:R)^before (b,t) i) ?_ ?_ i hi
    · intro hb
      change b = true at hb
      subst b
      have hz : (fun u : Face n => point R (n := n+1) (true,t) (false,u)) = 0 := by funext u; simp [point]
      change boundary R n _ t + point R (n := n+1) (true,t) (true,t) = (-1:R)^0
      rw [hz, map_zero]
      simp [point]
    · intro j hj
      change bit t j = true at hj
      have h := ih t j hj
      cases b
      · have he : (fun u : Face n => point R (n := n+1) (false,t) (false,u)) = point R t := by
          funext u; simp [point]
        change boundary R n _ (dropBit t j) + point R (n := n+1) (false,t) (true,dropBit t j) = _
        rw [he, h]
        simp [point, before]
      · have he : (fun u : Face n => point R (n := n+1) (true,t) (true,u)) = point R t := by
          funext u; simp [point]
        change -(boundary R n _ (dropBit t j)) = _
        rw [he, h]
        simp [before, pow_succ]

/-- The recursive sign exponent counts the occupied coordinates below the deletion. -/
theorem before_eq_card {n : ℕ} (s : Face n) (i : Fin n) :
    before s i = ((support s).filter (· < i)).card := by
  have aux {m : ℕ} (v : Face m) (a : Fin m) :
      before v a = ∑ k : Fin m, if bit v k = true ∧ k < a then 1 else 0 := by
    induction m with
    | zero => exact Fin.elim0 a
    | succ m ih =>
      obtain ⟨b,t⟩ := v
      refine Fin.cases ?_ (fun j => ?_) a
      · simp [before]
      · rw [Fin.sum_univ_succ]
        cases b <;> simp [bit,before,ih t j,Nat.add_comm]
  simp only [aux, Finset.sum_boole, Nat.cast_id]
  apply congrArg Finset.card
  ext j
  simp [support, and_assoc]

/-- At the j-th native exterior slot the sign exponent is exactly j. -/
theorem before_ordered {n q : ℕ} (s : {s : Face n // degree s = q}) (j : Fin q) :
    let S := faceEquivPowersetCard n q s
    before s.val (Set.powersetCard.ofFinEmbEquiv.symm S j) = j.val := by
  intro S
  let e := Set.powersetCard.ofFinEmbEquiv.symm S
  rw [before_eq_card]
  have he : ((support s.val).filter (· < e j)) = (Finset.Iio j).map e.toEmbedding := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro ⟨hk,hlt⟩
      obtain ⟨l,rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S k).2 hk
      exact ⟨l,e.lt_iff_lt.mp hlt,rfl⟩
    · rintro ⟨l,hl,rfl⟩
      exact ⟨(Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).1 ⟨l,rfl⟩,
        e.strictMono hl⟩
  rw [he, Finset.card_map, Fin.card_Iio]

/-- Native exterior-basis incidence for the Boolean boundary in each polynomial multidegree. -/
theorem boundary_point_slot {n q : ℕ} (s : {s : Face n // degree s = q+1}) (j : Fin (q+1)) :
    let S := faceEquivPowersetCard n (q+1) s
    let t := (faceEquivPowersetCard n q).symm (eraseSlot S j)
    boundary R n (point R s.val) t.val = (-1:R)^j.val := by
  intro S t
  let e := Set.powersetCard.ofFinEmbEquiv.symm S
  have hm : e j ∈ support s.val :=
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).1 ⟨j,rfl⟩
  have hb : bit t.val = bit (dropBit s.val (e j)) :=
    (bits_eraseSlot s j).trans (bit_dropBit s.val (e j)).symm
  have he : t.val = dropBit s.val (e j) := by
    simpa only [ofBits_bit] using congrArg (ofBits n) hb
  rw [he, boundary_point_deleted R _ _ (Finset.mem_filter.mp hm).2, before_ordered s j]

/-- Every nonzero singleton-boundary coefficient comes from deleting an occupied position. -/
theorem exists_deletion_of_boundary_point_ne {n : ℕ} (s t : Face n)
    (hn : boundary R n (point R s) t ≠ 0) :
    ∃ i : Fin n, bit s i = true ∧ dropBit s i = t := by
  induction n with
  | zero => exact (hn rfl).elim
  | succ n ih =>
    obtain ⟨a,s⟩ := s
    obtain ⟨b,t⟩ := t
    have row (x y : Bool) : (fun u : Face n => point R (n := n+1) (x,s) (y,u)) =
        (if y = x then point R s else 0) := by
      funext u
      cases x <;> cases y <;> simp [point]
    cases a <;> cases b
    · change boundary R n _ t + point R (n := n+1) (false,s) (true,t) ≠ 0 at hn
      rw [row false false] at hn
      simp only [if_pos rfl] at hn
      have h : boundary R n (point R s) t ≠ 0 := by simpa [point] using hn
      obtain ⟨i,hi,he⟩ := ih s t h
      exact ⟨i.succ, hi, congrArg (fun u : Face n => (false,u)) he⟩
    · change -(boundary R n _ t) ≠ 0 at hn
      rw [row false true] at hn
      simp at hn
    · change boundary R n _ t + point R (n := n+1) (true,s) (true,t) ≠ 0 at hn
      rw [row true false] at hn
      by_cases h : t = s
      · subst t; exact ⟨0,rfl,rfl⟩
      · simp [point,h] at hn
    · change -(boundary R n _ t) ≠ 0 at hn
      rw [row true true] at hn
      have h : boundary R n (point R s) t ≠ 0 := by simpa using hn
      obtain ⟨i,hi,he⟩ := ih s t h
      exact ⟨i.succ, hi, congrArg (fun u : Face n => (true,u)) he⟩
end BGG.PolynomialKoszulFiber
