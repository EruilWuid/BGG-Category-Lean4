import BGG.Lie.RootTriangular
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Data.Set.Finite.List

/-! A finite homogeneous basis of the actual negative-root Lie algebra. -/
noncomputable section
namespace BGG.Lie.RootTriangular
open LieAlgebra LieAlgebra.IsKilling Module LieModule
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Negative combinations, with natural-number coefficients. -/
def negativeCombination (n : Δ.support → ℕ) : Dual K H :=
  -∑ i, n i • (rootSystem H).root i

theorem negativeCombination_ne_zero {n : Δ.support → ℕ} (hn : n ≠ 0) :
    negativeCombination H Δ n ≠ 0 := by
  intro he
  have hi : LinearIndependent K (fun i : Δ.support => (rootSystem H).root i) :=
    Δ.linearIndepOn_root
  have hs : ∑ i, (n i : K) • (rootSystem H).root i = 0 := by
    simpa [negativeCombination, Nat.cast_smul_eq_nsmul] using he
  have hc := Fintype.linearIndependent_iff.mp hi (fun i => (n i : K)) hs
  exact hn (funext fun i => Nat.cast_eq_zero.mp (hc i))

/-- Exactly those roots in the nonzero negative integral cone of the supplied base. -/
def NegativeRoot := {α : H.root // ∃ n : Δ.support → ℕ,
  n ≠ 0 ∧ (rootSystem H).root α = negativeCombination H Δ n}

instance : Fintype (NegativeRoot H Δ) := by
  classical
  unfold NegativeRoot
  infer_instance

/-- The weight attached to a negative root index. -/
def negativeWeight (i : NegativeRoot H Δ) : Dual K H := (rootSystem H).root i.val

def negativeRootVector (i : NegativeRoot H Δ) : L := i.val.val.exists_ne_zero.choose

theorem negativeRootVector_mem (i : NegativeRoot H Δ) :
    negativeRootVector H Δ i ∈ rootSpace H (negativeWeight H Δ i) :=
  i.val.val.exists_ne_zero.choose_spec.1

theorem negativeRootVector_ne_zero (i : NegativeRoot H Δ) :
    negativeRootVector H Δ i ≠ 0 := i.val.val.exists_ne_zero.choose_spec.2

theorem negativeRootVector_mem_nNeg (i : NegativeRoot H Δ) :
    negativeRootVector H Δ i ∈ nNeg H Δ := by
  obtain ⟨n, hn, he⟩ := i.property
  change negativeRootVector H Δ i ∈ (nNeg H Δ).toSubmodule
  rw [nNeg_eq_rootSpace_sum]
  apply LieSubmodule.mem_iSup_of_mem n
  apply LieSubmodule.mem_iSup_of_mem hn
  have hm := negativeRootVector_mem H Δ i
  simpa [negativeWeight, he, negativeCombination, Finset.sum_neg_distrib] using hm

theorem negativeRootVector_linearIndependent : LinearIndependent K (negativeRootVector H Δ) := by
  have hi := (LieModule.iSupIndep_genWeightSpace K H L).comp
    (f := fun i : NegativeRoot H Δ => (negativeWeight H Δ i : H → K)) (by
      intro i j hij
      apply Subtype.ext
      apply (rootSystem H).root.injective
      exact LinearMap.ext (congrFun hij))
  exact iSupIndep.linearIndependent _ (LieSubmodule.iSupIndep_toSubmodule.mpr hi)
    (negativeRootVector_mem H Δ) (negativeRootVector_ne_zero H Δ)

theorem span_negativeRootVector :
    Submodule.span K (Set.range (negativeRootVector H Δ)) = (nNeg H Δ).toSubmodule := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact negativeRootVector_mem_nNeg H Δ i
  · rw [nNeg_eq_rootSpace_sum]
    simp only [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun n => iSup_le fun hn => ?_
    let χ : H → K := ∑ i, n i • -(rootSystem H).root i
    by_cases hz : rootSpace H χ = ⊥
    · simpa only [χ, hz, LieSubmodule.bot_toSubmodule] using
        (bot_le : (⊥ : Submodule K L) ≤ Submodule.span K (Set.range (negativeRootVector H Δ)))
    have hχ : χ = negativeCombination H Δ n := by
      simp [χ, negativeCombination, Finset.sum_neg_distrib]
    let α : H.root := ⟨⟨χ, hz⟩, by
      have hnz := negativeCombination_ne_zero H Δ hn
      simpa [Weight.IsNonZero, Weight.IsZero, hχ, LinearMap.coe_zero_iff] using hnz⟩
    let i : NegativeRoot H Δ := ⟨α, n, hn, LinearMap.ext (congrFun hχ)⟩
    have he : (rootSpace H χ).toSubmodule = K ∙ negativeRootVector H Δ i :=
      toSubmodule_rootSpace_eq_span α.val (H.isNonZero_coe_root α) _
        (negativeRootVector_ne_zero H Δ i) (negativeRootVector_mem H Δ i)
    change (rootSpace H χ).toSubmodule ≤ _
    rw [he]
    exact Submodule.span_le.mpr (by
      rintro x (rfl : x = negativeRootVector H Δ i)
      exact Submodule.subset_span (Set.mem_range_self i))

/-- A basis indexed by the finite set of negative roots. -/
def rootBasis : Module.Basis (NegativeRoot H Δ) K (nNeg H Δ) :=
  (Module.Basis.span (negativeRootVector_linearIndependent H Δ)).map
    (LinearEquiv.ofEq _ _ (span_negativeRootVector H Δ))

@[simp] theorem rootBasis_coe (i : NegativeRoot H Δ) :
    (rootBasis H Δ i : L) = negativeRootVector H Δ i := by
  simp only [rootBasis, Basis.map_apply, Basis.span_apply]
  rfl

theorem lie_rootBasis (h : H) (i : NegativeRoot H Δ) :
    ⁅(h : L), (rootBasis H Δ i : L)⁆ = negativeWeight H Δ i h • (rootBasis H Δ i : L) := by
  rw [rootBasis_coe]
  exact lie_eq_smul_of_mem_rootSpace (negativeRootVector_mem H Δ i) h

/-- Reindexing to the finite ordinal used by the PBW implementation. -/
def rootBasisIndexEquiv : NegativeRoot H Δ ≃ Fin (finrank K (nNeg H Δ)) :=
  (rootBasis H Δ).indexEquiv (Module.finBasis K (nNeg H Δ))

def negativeRootBasis : Module.Basis (Fin (finrank K (nNeg H Δ))) K (nNeg H Δ) :=
  (rootBasis H Δ).reindex (rootBasisIndexEquiv H Δ)

def negativeRootWeight (i : Fin (finrank K (nNeg H Δ))) : Dual K H :=
  negativeWeight H Δ ((rootBasisIndexEquiv H Δ).symm i)

theorem lie_negativeRootBasis (h : H) (i : Fin (finrank K (nNeg H Δ))) :
    ⁅(h : L), (negativeRootBasis H Δ i : L)⁆ =
      negativeRootWeight H Δ i h • (negativeRootBasis H Δ i : L) := by
  simpa [negativeRootBasis, negativeRootWeight] using
    lie_rootBasis H Δ h ((rootBasisIndexEquiv H Δ).symm i)

/-- Explicit nonnegative simple-root coordinates of each negative basis weight. -/
def negativeRootCoefficients (i : Fin (finrank K (nNeg H Δ))) : Δ.support → ℕ :=
  ((rootBasisIndexEquiv H Δ).symm i).property.choose

theorem negativeRootCoefficients_ne_zero (i : Fin (finrank K (nNeg H Δ))) :
    negativeRootCoefficients H Δ i ≠ 0 :=
  ((rootBasisIndexEquiv H Δ).symm i).property.choose_spec.1

theorem negativeRootWeight_eq (i : Fin (finrank K (nNeg H Δ))) :
    negativeRootWeight H Δ i = negativeCombination H Δ (negativeRootCoefficients H Δ i) :=
  ((rootBasisIndexEquiv H Δ).symm i).property.choose_spec.2

theorem negativeRootWeight_ne_zero (i : Fin (finrank K (nNeg H Δ))) :
    negativeRootWeight H Δ i ≠ 0 := by
  rw [negativeRootWeight_eq]
  exact negativeCombination_ne_zero H Δ (negativeRootCoefficients_ne_zero H Δ i)

@[simp] theorem negativeCombination_add (m n : Δ.support → ℕ) :
    negativeCombination H Δ (m + n) = negativeCombination H Δ m + negativeCombination H Δ n := by
  simp [negativeCombination, add_smul, Finset.sum_add_distrib, add_comm]

theorem negativeCombination_injective : Function.Injective (negativeCombination H Δ) := by
  intro n m he
  have hi : LinearIndependent K (fun i : Δ.support => (rootSystem H).root i) :=
    Δ.linearIndepOn_root
  have hs : ∑ i, (n i : K) • (rootSystem H).root i =
      ∑ i, (m i : K) • (rootSystem H).root i := by
    simpa [negativeCombination, Nat.cast_smul_eq_nsmul] using he
  have hc := Fintype.linearIndependent_iffₛ.mp hi (fun i => (n i : K)) (fun i => (m i : K)) hs
  exact funext fun i => Nat.cast_injective (hc i)

theorem exists_negativeCombination_list {w : List (Fin (finrank K (nNeg H Δ)))} (hw : w ≠ []) :
    ∃ n : Δ.support → ℕ, n ≠ 0 ∧
      (w.map (negativeRootWeight H Δ)).sum = negativeCombination H Δ n := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons i w ih =>
    by_cases he : w = []
    · subst w
      exact ⟨negativeRootCoefficients H Δ i, negativeRootCoefficients_ne_zero H Δ i,
        by simp [negativeRootWeight_eq]⟩
    · obtain ⟨n, hn, heq⟩ := ih he
      refine ⟨negativeRootCoefficients H Δ i + n, ?_, ?_⟩
      · simp [negativeRootCoefficients_ne_zero H Δ i]
      · simp [heq, negativeCombination_add, negativeRootWeight_eq]

/-- No nonempty PBW word has zero root weight. -/
theorem negativeRootWeight_list_sum_eq_zero_iff (w : List (Fin (finrank K (nNeg H Δ)))) :
    (w.map (negativeRootWeight H Δ)).sum = 0 ↔ w = [] := by
  constructor
  · intro hz
    by_contra hw
    obtain ⟨n, hn, he⟩ := exists_negativeCombination_list H Δ hw
    exact negativeCombination_ne_zero H Δ hn (he.symm.trans hz)
  · rintro rfl; simp

/-- Simple-root multiplicities of a word in negative root vectors. -/
def negativeWordCoefficients (w : List (Fin (finrank K (nNeg H Δ)))) : Δ.support → ℕ :=
  (w.map (negativeRootCoefficients H Δ)).sum

theorem negativeWordWeight_eq (w : List (Fin (finrank K (nNeg H Δ)))) :
    (w.map (negativeRootWeight H Δ)).sum = negativeCombination H Δ (negativeWordCoefficients H Δ w) := by
  induction w with
  | nil => simp [negativeWordCoefficients, negativeCombination]
  | cons i w ih =>
    simpa only [negativeWordCoefficients, List.map_cons, List.sum_cons,
      negativeCombination_add, negativeRootWeight_eq] using congrArg
        (fun z => negativeRootWeight H Δ i + z) ih

theorem negativeRoot_height_pos (i : Fin (finrank K (nNeg H Δ))) :
    0 < ∑ j, negativeRootCoefficients H Δ i j := by
  by_contra! hz
  apply negativeRootCoefficients_ne_zero H Δ i
  funext j
  apply Nat.eq_zero_of_le_zero
  exact (Finset.single_le_sum (fun k _ => Nat.zero_le (negativeRootCoefficients H Δ i k))
    (Finset.mem_univ j)).trans hz

theorem negativeWord_length_le_height (w : List (Fin (finrank K (nNeg H Δ)))) :
    w.length ≤ ∑ j, negativeWordCoefficients H Δ w j := by
  induction w with
  | nil => simp [negativeWordCoefficients]
  | cons i w ih =>
    have hp := negativeRoot_height_pos H Δ i
    have he : (∑ j, negativeWordCoefficients H Δ (i :: w) j) =
        (∑ j, negativeRootCoefficients H Δ i j) + ∑ j, negativeWordCoefficients H Δ w j := by
      simp [negativeWordCoefficients, Finset.sum_add_distrib]
    rw [he, List.length_cons]
    omega

/-- Every root weight is attained by only finitely many negative-root words.
In particular the ordered PBW words of a prescribed Verma weight form a finite set. -/
theorem finite_negativeWordWeight_fiber (χ : Dual K H) :
    {w : List (Fin (finrank K (nNeg H Δ))) | (w.map (negativeRootWeight H Δ)).sum = χ}.Finite := by
  classical
  by_cases he : ∃ w : List (Fin (finrank K (nNeg H Δ))), (w.map (negativeRootWeight H Δ)).sum = χ
  · obtain ⟨w₀, hw₀⟩ := he
    apply (List.finite_length_le (Fin (finrank K (nNeg H Δ)))
      (∑ j, negativeWordCoefficients H Δ w₀ j)).subset
    intro w hw
    have hc : negativeWordCoefficients H Δ w = negativeWordCoefficients H Δ w₀ :=
      negativeCombination_injective H Δ ((negativeWordWeight_eq H Δ w).symm.trans
        (hw.trans (hw₀.symm.trans (negativeWordWeight_eq H Δ w₀))))
    simpa only [Set.mem_ofPred_eq, hc] using negativeWord_length_le_height H Δ w
  · have hs : {w : List (Fin (finrank K (nNeg H Δ))) | (w.map (negativeRootWeight H Δ)).sum = χ} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hw => he ⟨w, hw⟩
    rw [hs]
    exact Set.finite_empty

end BGG.Lie.RootTriangular






