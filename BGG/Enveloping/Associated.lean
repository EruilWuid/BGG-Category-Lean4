import BGG.Enveloping.Filtration
import BGG.Enveloping.PBW.Leading

/-! Coordinate description of the word filtration and its leading homogeneous symbols. -/
noncomputable section
namespace BGG.PBW
open Module
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}

/-- The PBW coordinates of an enveloping element. -/
abbrev coordinates (b : Basis (Fin n) R L) := normalFormFromEnveloping b

/-- The inverse direction of the PBW coordinate isomorphism. -/
@[simp] theorem normalFormEval_coordinates (b : Basis (Fin n) R L)
    (x : UniversalEnvelopingAlgebra R L) : normalFormEval b (coordinates b x) = x := by
  obtain ⟨v, rfl⟩ := normalFormEval_surjective b x
  rw [normalFormFromEnveloping_leftInverse]

/-- The filtration consists exactly of coordinates supported in degrees at most `d`. -/
theorem mem_wordFiltration_iff (b : Basis (Fin n) R L) (d : ℕ)
    (x : UniversalEnvelopingAlgebra R L) :
    x ∈ wordFiltration b d ↔ ∀ w : OrderedWord n, d < w.val.length → coordinates b x w = 0 := by
  classical
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      intro w hw
      rw [normalFormFromEnveloping_word]
      exact normalForm_apply_eq_zero_of_length_lt b v w (by omega)
    | zero => simp
    | add x y _ _ hx hy => intro w hw; simp [hx w hw, hy w hw]
    | smul r x _ hx => intro w hw; simp [hx w hw]
  · intro hx
    rw [← normalFormEval_coordinates b x]
    change (coordinates b x).sum (fun w r => r • word b w.val) ∈ wordFiltration b d
    apply Submodule.sum_mem
    intro w hw
    apply Submodule.smul_mem
    apply word_mem_filtration
    by_contra hn
    have hz := hx w (by omega)
    exact (Finsupp.mem_support_iff.mp hw) hz

/-- The degree-`d` homogeneous symbol, expressed in the PBW monomial coordinates. -/
def homogeneousSymbol (b : Basis (Fin n) R L) (d : ℕ) :
    UniversalEnvelopingAlgebra R L →ₗ[R] (OrderedWord n →₀ R) where
  toFun x := (coordinates b x).filter (fun w => w.val.length = d)
  map_add' x y := by ext w; simp [Finsupp.filter_apply]
  map_smul' r x := by ext w; simp [Finsupp.filter_apply]

@[simp] theorem homogeneousSymbol_apply (b : Basis (Fin n) R L) (d : ℕ)
    (x : UniversalEnvelopingAlgebra R L) (w : OrderedWord n) :
    homogeneousSymbol b d x w = if w.val.length = d then coordinates b x w else 0 := by
  classical
  rfl

/-- Vanishing of the symbol is precisely a strict drop in filtration degree. -/
theorem homogeneousSymbol_eq_zero_iff (b : Basis (Fin n) R L) (d : ℕ)
    (x : UniversalEnvelopingAlgebra R L) (hx : x ∈ wordFiltration b (d + 1)) :
    homogeneousSymbol b (d + 1) x = 0 ↔ x ∈ wordFiltration b d := by
  rw [mem_wordFiltration_iff]
  constructor
  · intro h w hw
    by_cases he : w.val.length = d + 1
    · have hh := DFunLike.congr_fun h w
      simpa [he] using hh
    · exact (mem_wordFiltration_iff b (d + 1) x).mp hx w (by omega)
  · intro h
    ext w
    by_cases he : w.val.length = d + 1
    · simp [he, h w (by omega)]
    · simp [he]

/-- In each finite filtration piece, the ordered words already span. -/
theorem wordFiltration_eq_ordered_span (b : Basis (Fin n) R L) (d : ℕ) :
    wordFiltration b d = Submodule.span R
      {x | ∃ w : OrderedWord n, w.val.length ≤ d ∧ word b w.val = x} := by
  classical
  apply le_antisymm
  · intro x hx
    have hc := (mem_wordFiltration_iff b d x).mp hx
    rw [← normalFormEval_coordinates b x]
    change (coordinates b x).sum (fun w r => r • word b w.val) ∈ _
    apply Submodule.sum_mem
    intro w hw
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨w, ?_, rfl⟩
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hw) (hc w (by omega))
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    exact word_mem_filtration b w.val hw
end BGG.PBW


