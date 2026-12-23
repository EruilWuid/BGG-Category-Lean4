import BGG.Enveloping.PBW.Basis
import Mathlib.RingTheory.FilteredAlgebra.Basic

/-! The word-length filtration of the enveloping algebra. -/
noncomputable section
namespace BGG.PBW
open Module
variable {R L I : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Products of at most `d` basis generators. -/
def wordFiltration (b : Basis I R L) (d : ℕ) : Submodule R (UniversalEnvelopingAlgebra R L) :=
  Submodule.span R {x | ∃ w : List I, w.length ≤ d ∧ word b w = x}

theorem word_mem_filtration (b : Basis I R L) (w : List I) {d : ℕ} (h : w.length ≤ d) :
    word b w ∈ wordFiltration b d := Submodule.subset_span ⟨w, h, rfl⟩

theorem wordFiltration_mono (b : Basis I R L) : Monotone (wordFiltration b) := by
  intro i j hij
  apply Submodule.span_mono
  rintro x ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans hij, rfl⟩

theorem one_mem_wordFiltration (b : Basis I R L) (d : ℕ) :
    (1 : UniversalEnvelopingAlgebra R L) ∈ wordFiltration b d := by
  simpa using word_mem_filtration b [] (Nat.zero_le d)

theorem mul_mem_wordFiltration (b : Basis I R L) {i j : ℕ}
    {x y : UniversalEnvelopingAlgebra R L}
    (hx : x ∈ wordFiltration b i) (hy : y ∈ wordFiltration b j) :
    x * y ∈ wordFiltration b (i + j) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      simpa using word_mem_filtration b (u ++ v) (by simpa using Nat.add_le_add hu hv)
    | zero => simp
    | add x y _ _ hx hy => simpa [mul_add] using (wordFiltration b _).add_mem hx hy
    | smul r x _ hx => simpa [mul_smul_comm] using (wordFiltration b _).smul_mem r hx
  | zero => simp
  | add x y _ _ hx hy => simpa [add_mul] using (wordFiltration b _).add_mem hx hy
  | smul r x _ hx => simpa [smul_mul_assoc] using (wordFiltration b _).smul_mem r hx

/-- Every enveloping-algebra element has finite word degree. -/
theorem exists_mem_wordFiltration (b : Basis I R L) (x : UniversalEnvelopingAlgebra R L) :
    ∃ d, x ∈ wordFiltration b d := by
  have hx : x ∈ Submodule.span R (Set.range (word b)) := by rw [span_word]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨w, rfl⟩ := hx; exact ⟨w.length, word_mem_filtration b w le_rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    exact ⟨max i j, (wordFiltration b _).add_mem
      (wordFiltration_mono b (le_max_left _ _) hi)
      (wordFiltration_mono b (le_max_right _ _) hj)⟩
  | smul r x _ hx => obtain ⟨i, hi⟩ := hx; exact ⟨i, Submodule.smul_mem _ r hi⟩

/-- A permutation of generators changes the product by strictly shorter terms. -/
theorem perm_sub_mem_wordFiltration (b : Basis I R L) {u v : List I}
    (h : u.Perm v) {d : ℕ} (hd : u.length ≤ d + 1) :
    word b u - word b v ∈ wordFiltration b d := by
  simpa using perm_sub_mem b (wordFiltration b d) (d + 1)
    (fun w hw => word_mem_filtration b w (by omega)) h [] (by simpa using hd)

/-- The commutator of degrees `i` and `j` has degree at most `i+j-1`.
This formulation also covers the degree-zero boundary without truncated subtraction. -/
theorem commutator_mem_wordFiltration (b : Basis I R L) {i j d : ℕ}
    (hij : i + j ≤ d + 1) {x y : UniversalEnvelopingAlgebra R L}
    (hx : x ∈ wordFiltration b i) (hy : y ∈ wordFiltration b j) :
    x * y - y * x ∈ wordFiltration b d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      simpa using perm_sub_mem_wordFiltration b (List.perm_append_comm (l₁ := u) (l₂ := v))
        (by simp only [List.length_append]; omega : (u ++ v).length ≤ d + 1)
    | zero => simp
    | add x y _ _ hx hy =>
      simpa only [mul_add, add_mul, add_sub_add_comm] using (wordFiltration b d).add_mem hx hy
    | smul r x _ hx =>
      simpa only [mul_smul_comm, smul_mul_assoc, ← smul_sub] using
        (wordFiltration b d).smul_mem r hx
  | zero => simp
  | add x y _ _ hx hy =>
    simpa only [mul_add, add_mul, add_sub_add_comm] using (wordFiltration b d).add_mem hx hy
  | smul r x _ hx =>
    simpa only [mul_smul_comm, smul_mul_assoc, ← smul_sub] using
      (wordFiltration b d).smul_mem r hx

end BGG.PBW

