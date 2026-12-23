import BGG.Examples.Sl3.ExteriorWeightTable
import BGG.Examples.Sl3.ShapovalovExample
import BGG.Examples.Sl3.OrbitCoordinates

/-! The last column of the A₂ table in §6.4. The weight -α-β is present
in two exterior degrees but is not in the dot orbit of zero. -/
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

open BGG.Weight

def dotZeroPair (i : Fin 6) : ℕ × ℕ :=
  ![(0,0),(1,0),(0,1),(2,1),(1,2),(2,2)] i

def specialTable : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0,0)}
  | 1 => {(1,0),(0,1)}
  | 2 => {(2,1),(1,2)}
  | 3 => {(2,2)}
  | _ => ∅

theorem dotZeroPair_weight (i : Fin 6) :
    orbitWeight 0 i = negativeSimpleWeight (dotZeroPair i).1 (dotZeroPair i).2 := by
  have h (i : Fin 2) : Center.rho cartan Δ (simpleCoroot i) = 1 := by
    rw [← generator_simple_h,Center.rho_coroot]
  have h₀ : ((0:Wt)+Center.rho cartan Δ) (matrixCoroot 0 1) = -(-1:ℂ) := by
    simpa [simpleCoroot_eq] using h 0
  have h₁ : ((0:Wt)+Center.rho cartan Δ) (matrixCoroot 1 2) = -(-1:ℂ) := by
    simpa [simpleCoroot_eq] using h 1
  rw [orbitWeight_coordinates 0 (-1) (-1) h₀ h₁,zero_add]
  fin_cases i <;> norm_num [dotZeroPair,orbitIncrement,simpleWeight,negativeSimpleWeight] <;> module

theorem dotZeroPair_mem : ∀ i : Fin 6, dotZeroPair i ∈ specialTable (sixLength i) := by decide

theorem specialTable_onto (n : ℕ) (z : ℕ × ℕ) (hz : z ∈ specialTable n) :
    ∃ i : Fin 6, sixLength i = n ∧ dotZeroPair i = z := by
  match n with
  | 0 => simp [specialTable] at hz; subst z; decide
  | 3 => simp [specialTable] at hz; subst z; decide
  | 1 | 2 =>
    simp only [specialTable,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> decide
  | n+4 => simp [specialTable] at hz

theorem special_weight_table (n : ℕ) (μ : Wt) :
    (∃ w : Weyl, weylLength cartan Δ w = n ∧ Center.dotAction cartan Δ w.val 0 = μ) ↔
      ∃ z ∈ specialTable n, negativeSimpleWeight z.1 z.2 = μ := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨i,rfl⟩ := weylElement_surjective w
    rw [weylLength_element] at hw
    exact ⟨dotZeroPair i,hw ▸ dotZeroPair_mem i,(dotZeroPair_weight i).symm⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨i,hi,rfl⟩ := specialTable_onto n z hz
    exact ⟨weylElement i,(weylLength_element i).trans hi,dotZeroPair_weight i⟩

theorem special_weight_multiplicity (n : ℕ) (i : Fin 6) :
    finrank ℂ (LieModule.weightSpace (⋀[ℂ]^n (X)) (orbitWeight 0 i)) =
      if n = sixLength i then 1 else 0 := by
  rw [dotZeroPair_weight,exterior_coordinate_table]
  change (if dotZeroPair i ∈ wedgeTable n then 1 else 0) = _
  match n with
  | 0 | 1 | 2 | 3 => fin_cases i <;> decide
  | n+4 =>
    have h : sixLength i ≤ 3 := by fin_cases i <;> decide
    rw [ite_eq_right (show n+4 ≠ sixLength i by omega)]
    simp [wedgeTable]

theorem negative_gamma_not_dot_zero (w : Weyl) :
    Center.dotAction cartan Δ w.val 0 ≠ negativeSimpleWeight 1 1 := by
  obtain ⟨i,rfl⟩ := weylElement_surjective w
  change orbitWeight 0 i ≠ _
  rw [dotZeroPair_weight,ne_eq,negativeSimpleWeight_eq_iff]
  fin_cases i <;> decide

end BGG.Examples.Sl3
