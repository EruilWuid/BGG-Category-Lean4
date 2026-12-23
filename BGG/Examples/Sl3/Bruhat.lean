import BGG.Examples.Sl3.Weyl
import BGG.Verma.BGGNecessity

/-! Length, Bruhat order, and actual Verma composition support for sl3. -/
noncomputable section
namespace BGG.Examples.Sl3
open LieAlgebra.IsKilling BGG.Weight
open scoped Classical
set_option maxHeartbeats 1000000

/-- Two indices in the proved actual simple-root support. -/
def simpleIndex (i : Fin 2) : standardBase.support :=
  if i = 0 then ⟨matrixRoot 0 1 (by decide), by simp [standardBase, simpleSupport]⟩
  else ⟨matrixRoot 1 2 (by decide), by simp [standardBase, simpleSupport]⟩

/-- The support-index and concrete-matrix simple reflections agree. -/
theorem weylSimple_simpleIndex (i : Fin 2) :
    weylSimple cartan standardBase (simpleIndex i) = simpleWeyl i := by
  fin_cases i <;> rfl

/-- Concrete words in the actual two simple roots for all six Weyl elements. -/
def canonicalWord (i : Fin 6) : List standardBase.support :=
  ![[], [simpleIndex 0], [simpleIndex 1], [simpleIndex 0, simpleIndex 1],
    [simpleIndex 1, simpleIndex 0], [simpleIndex 0, simpleIndex 1, simpleIndex 0]] i

/-- Evaluation of each displayed word is the corresponding actual Weyl element. -/
theorem canonicalWord_eval (i : Fin 6) :
    weylWord cartan standardBase (canonicalWord i) = weylElement i := by
  fin_cases i <;> simp [canonicalWord, weylWord_cons, weylSimple_simpleIndex,
    weylElement, mul_assoc]

/-- Candidate lengths in the fixed six-element enumeration. -/
def sixLength (i : Fin 6) : ℕ := ![0, 1, 1, 2, 2, 3] i

/-- A simple reflection changes the candidate length by at most one. -/
theorem sixLength_simpleLeft (i : Fin 2) (j : Fin 6) :
    sixLength (simpleLeftIndex i j) ≤ sixLength j + 1 := by
  fin_cases i <;> fin_cases j <;> decide

/-- No actual simple-reflection word is shorter than the candidate length. -/
theorem sixLength_le_word_length (a : List standardBase.support) (j : Fin 6)
    (ha : weylWord cartan standardBase a = weylElement j) : sixLength j ≤ a.length := by
  induction a generalizing j with
  | nil =>
    have hj : j = 0 := weylElement_injective (ha.symm.trans rfl)
    subst j
    decide
  | cons b a ih =>
    obtain ⟨k, hk⟩ := weylElement_surjective (weylWord cartan standardBase a)
    have hb := weylSimple_cases b
    have hi := ih k hk.symm
    rcases hb with hb | hb
    · have hj : j = simpleLeftIndex 0 k := by
        apply weylElement_injective
        rw [← ha, weylWord_cons, ← hk, hb, simpleWeyl_mul_element]
      rw [hj, List.length_cons]
      exact (sixLength_simpleLeft 0 k).trans (Nat.add_le_add_right hi 1)
    · have hj : j = simpleLeftIndex 1 k := by
        apply weylElement_injective
        rw [← ha, weylWord_cons, ← hk, hb, simpleWeyl_mul_element]
      rw [hj, List.length_cons]
      exact (sixLength_simpleLeft 1 k).trans (Nat.add_le_add_right hi 1)

/-- The six numbers are the genuine minimal simple-reflection lengths. -/
theorem weylLength_element (i : Fin 6) :
    weylLength cartan standardBase (weylElement i) = sixLength i := by
  apply le_antisymm
  · have h := weylLength_word_le cartan standardBase (canonicalWord i)
    rw [canonicalWord_eval] at h
    have hl : (canonicalWord i).length = sixLength i := by fin_cases i <;> rfl
    rwa [hl] at h
  · obtain ⟨a, ha, he⟩ := exists_weylReduced cartan standardBase (weylElement i)
    have h := sixLength_le_word_length a i he
    rw [← ha, he] at h
    exact h

/-- Every displayed canonical word is reduced in the actual Weyl group. -/
theorem canonicalWord_reduced (i : Fin 6) :
    WeylReduced cartan standardBase (canonicalWord i) := by
  rw [WeylReduced, canonicalWord_eval, weylLength_element]
  fin_cases i <;> rfl

/-- Complete Bruhat table for the actual matrix Weyl group. -/
theorem weylBruhatLE_element_iff (i j : Fin 6) :
    WeylBruhatLE cartan standardBase (weylElement i) (weylElement j) ↔
      i = j ∨ sixLength i < sixLength j := by
  constructor
  · intro h
    rcases weylBruhatLE_eq_or_length_lt cartan standardBase h with h | h
    · exact Or.inl (weylElement_injective h)
    · exact Or.inr (by simpa only [weylLength_element] using h)
  · rintro (rfl | h)
    · exact .refl
    have subword (a b : Fin 6) (hab : (canonicalWord a).Sublist (canonicalWord b)) :
        WeylBruhatLE cartan standardBase (weylElement a) (weylElement b) := by
      rw [← canonicalWord_eval a, ← canonicalWord_eval b]
      exact weylBruhatLE_of_reduced_sublist cartan standardBase
        (canonicalWord_reduced b) (canonicalWord_reduced a) hab
    fin_cases i <;> fin_cases j <;> norm_num [sixLength] at h
    all_goals exact subword _ _ (by simp [canonicalWord])

/-- Highest weights of the six actual Verma modules on the chosen dot orbit. -/
def orbitWeight (lam : cartan →ₗ[ℂ] ℂ) (i : Fin 6) : cartan →ₗ[ℂ] ℂ :=
  BGG.Center.dotAction cartan standardBase (weylElement i).val lam

/-- A regular antidominant integral input gives six distinct actual highest weights. -/
theorem orbitWeight_injective {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) :
    Function.Injective (orbitWeight lam) := by
  intro i j he
  exact weylElement_injective (weylDot_injective cartan standardBase hlam he)

/-- The complete positive composition-multiplicity table of the actual six Verma modules. -/
theorem composition_support_table {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i j : Fin 6) :
    0 < BGG.characterMultiplicity cartan standardBase
      (BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam j)) (orbitWeight lam i) ↔
      i = j ∨ sixLength i < sixLength j := by
  unfold orbitWeight
  rw [BGG.Verma.characterMultiplicity_pos_iff_weylBruhatLE cartan standardBase hlam,
    weylBruhatLE_element_iff]

/-- The same table describes existence of injective maps between the actual Verma modules. -/
theorem embedding_table {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i j : Fin 6) :
    BGG.Verma.Embeds cartan standardBase (orbitWeight lam i) (orbitWeight lam j) ↔
      i = j ∨ sixLength i < sixLength j := by
  unfold orbitWeight
  rw [BGG.Verma.embeds_iff_weylBruhatLE cartan standardBase hlam, weylBruhatLE_element_iff]

end BGG.Examples.Sl3
