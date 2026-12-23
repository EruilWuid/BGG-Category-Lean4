import BGG.Examples.Sl3.Partition
import BGG.Lie.BorelExteriorWeights

/-! The eight exterior monomials in the A₂ example of §6.4. -/
set_option Elab.async false
noncomputable section
namespace BGG.Examples.Sl3
open LieAlgebra.IsKilling BGG.Lie.RootTriangular Module BGG.Lie.BorelExteriorWeights
open scoped Classical
local notation "Δ" => standardBase
local notation "Wt" => cartan →ₗ[ℂ] ℂ
local notation "I" => Fin (finrank ℂ (nNeg cartan Δ))
local notation "X" => BGG.Lie.BorelQuotient.Space cartan Δ
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false


def wedgeBits (s : Finset (Fin 3)) (i : Fin 3) : ℕ := if i ∈ s then 1 else 0

def wedgePair (s : Finset (Fin 3)) : ℕ × ℕ :=
  (wedgeBits s 0 + wedgeBits s 2, wedgeBits s 1 + wedgeBits s 2)

def wedgeTable : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0,0)}
  | 1 => {(1,0),(0,1),(1,1)}
  | 2 => {(2,1),(1,2),(1,1)}
  | 3 => {(2,2)}
  | _ => ∅

theorem wedgePair_mem : ∀ s : Finset (Fin 3), wedgePair s ∈ wedgeTable s.card := by decide

theorem wedgePair_unique : ∀ s t : Finset (Fin 3), s.card = t.card →
    wedgePair s = wedgePair t → s = t := by decide

theorem wedgePair_onto (n : ℕ) (z : ℕ × ℕ) (hz : z ∈ wedgeTable n) :
    ∃ s : Finset (Fin 3), s.card = n ∧ wedgePair s = z := by
  match n with
  | 0 => simp [wedgeTable] at hz; subst z; decide
  | 3 => simp [wedgeTable] at hz; subst z; decide
  | 1 | 2 =>
    simp only [wedgeTable,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> decide
  | n+4 => simp [wedgeTable] at hz

def wedgeSubset {n : ℕ} (s : Set.powersetCard (I) n) : Finset (Fin 3) :=
  s.val.map negativeLetterIndex.symm.toEmbedding

theorem wedgeSubset_card {n : ℕ} (s : Set.powersetCard (I) n) :
    (wedgeSubset s).card = n := by rw [wedgeSubset,Finset.card_map,s.property]

theorem wedgeSubset_recover {n : ℕ} (s : Set.powersetCard (I) n) :
    (wedgeSubset s).map negativeLetterIndex.toEmbedding = s.val := by
  ext i
  simp [wedgeSubset]

theorem wedgeSubset_onto (n : ℕ) (s : Finset (Fin 3)) (h : s.card = n) :
    ∃ t : Set.powersetCard (I) n, wedgeSubset t = s := by
  refine ⟨⟨s.map negativeLetterIndex.toEmbedding,by change (s.map negativeLetterIndex.toEmbedding).card = n; rw [Finset.card_map,h]⟩,?_⟩
  ext i
  simp [wedgeSubset]

theorem wedgeWeight_coordinates {n : ℕ} (s : Set.powersetCard (I) n) :
    exteriorWeight cartan Δ n s = negativeSimpleWeight (wedgePair (wedgeSubset s)).1
      (wedgePair (wedgeSubset s)).2 := by
  let a := rootExponentEquiv.symm (wedgeBits (wedgeSubset s))
  have ha (i : I) : a i = if i ∈ s.val then 1 else 0 := by
    change wedgeBits (wedgeSubset s) (negativeLetterIndex.symm i) = _
    simp [wedgeBits,wedgeSubset]
  have he : exteriorWeight cartan Δ n s = Verma.negativeExponentWeight cartan Δ a := by
    rw [exteriorWeight_eq_sum,Verma.negativeExponentWeight,Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ (by simp)]
    simp only [ha,ite_smul,one_smul,zero_smul,← Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [he,negativeExponentWeight_coordinates]
  unfold a
  rw [Equiv.apply_symm_apply]
  rfl

end BGG.Examples.Sl3
