import BGG.CategoryO.TranslationWallWord
import BGG.Examples.Sl3.NonSimpleRootExample

/-! The finite label expansions for the two simple wall words in Humphreys 7.16. -/

noncomputable section

namespace BGG.Examples.Sl3

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CategoryO
open TranslationVermaFiltration TranslationCharacters TranslationWallWord BGG.Weight
open scoped Classical

local notation "Δ" => standardBase
local notation "Wt" => cartan →ₗ[ℂ] ℂ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

/-- Inversion in the genuine six-element Weyl group. -/
def inverseIndex (j : Fin 6) : Fin 6 := ![0,1,2,4,3,5] j

theorem weylElement_inv_index (j : Fin 6) : (weylElement j)⁻¹ = weylElement (inverseIndex j) := by
  fin_cases j <;> norm_num [weylElement,inverseIndex,mul_inv_rev,simpleWeyl_inv,mul_assoc]

/-- Right multiplication of the six actual Weyl elements by a simple reflection. -/
def simpleRightIndex (i : Fin 2) (j : Fin 6) : Fin 6 :=
  inverseIndex (simpleLeftIndex i (inverseIndex j))

theorem weylElement_mul_simpleWeyl (i : Fin 2) (j : Fin 6) :
    weylElement j*simpleWeyl i = weylElement (simpleRightIndex i j) := by
  have h : (weylElement j*simpleWeyl i)⁻¹ = weylElement (simpleLeftIndex i (inverseIndex j)) := by
    rw [mul_inv_rev,simpleWeyl_inv,weylElement_inv_index,simpleWeyl_mul_element]
  exact (inv_inv _).symm.trans ((congrArg Inv.inv h).trans (weylElement_inv_index _))

/-- Compute the finite label list in the six-element matrix Weyl group. -/
def finiteWallExpand : List (Fin 2) → List (Fin 6) → List (Fin 6)
  | [], l => l
  | i::w, l => finiteWallExpand w (l.flatMap fun j => [j,simpleRightIndex i j])

theorem expand_eq_finiteWallExpand (w : List (Fin 2)) (l : List (Fin 6)) :
    TranslationWallWord.expand cartan Δ (w.map simpleIndex) (l.map weylElement) =
      (finiteWallExpand w l).map weylElement := by
  induction w generalizing l with
  | nil => rfl
  | cons i w ih =>
    have h (l : List (Fin 6)) :
        (l.map weylElement).flatMap (fun a => [a,a*weylSimple cartan Δ (simpleIndex i)]) =
          (l.flatMap fun j => [j,simpleRightIndex i j]).map weylElement := by
      induction l with
      | nil => rfl
      | cons j l ih =>
        simp only [List.map_cons,List.flatMap_cons,List.map_append,List.map_nil,
          weylSimple_simpleIndex,weylElement_mul_simpleWeyl] at ih ⊢
        rw [ih]
    simp only [List.map_cons,TranslationWallWord.expand,finiteWallExpand,h,ih]

/-- Either rank-two word visits all six labels, with two occurrences repeated, starting from either end. -/
theorem finiteWallExpand_121 (a : Fin 6) (ha : a=0 ∨ a=5) :
    (finiteWallExpand [0,1,0] [a]).length = 8 ∧ (finiteWallExpand [0,1,0] [a]).toFinset = Finset.univ := by
  rcases ha with rfl | rfl <;> decide

theorem finiteWallExpand_212 (a : Fin 6) (ha : a=0 ∨ a=5) :
    (finiteWallExpand [1,0,1] [a]).length = 8 ∧ (finiteWallExpand [1,0,1] [a]).toFinset = Finset.univ := by
  rcases ha with rfl | rfl <;> decide

/-- The two actual three-step wall words give eight-factor standard flags on the indicated Verma modules. -/
theorem two_wall_words_vermaFlags (lam : Wt) (h : DominantIntegral cartan Δ lam) (a : Fin 6)
    (u : Fin 2) :
    ∃ F : VermaFiltration (M := ((TranslationWallWord.word cartan Δ lam h
      ([u,1-u,u].map simpleIndex)).obj (orbitVerma cartan Δ lam (weylElement a))).obj) cartan Δ,
      F.length = 8 := by
  obtain ⟨F,hF⟩ := TranslationWallWord.word_vermaFlag_length cartan Δ lam h
    ([u,1-u,u].map simpleIndex) (weylElement a)
  exact ⟨F,hF⟩

/-- The extra near-dominant label is the simple right translate of the dominant one. -/
def firstWallIndex (i : Fin 2) : Fin 6 := ![1,2] i

theorem dominant_expansion_perm (i : Fin 2) :
    (finiteWallExpand [i,1-i,i] [0]).Perm (List.finRange 6 ++ [0,firstWallIndex i]) := by
  fin_cases i <;> decide

theorem antidominant_expansion_perm (i : Fin 2) :
    (finiteWallExpand [i,1-i,i] [5]).Perm (List.finRange 6 ++ [5,simpleRightIndex i 5]) := by
  fin_cases i <;> decide

end BGG.Examples.Sl3
