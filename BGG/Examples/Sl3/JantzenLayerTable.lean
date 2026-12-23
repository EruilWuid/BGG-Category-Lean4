import BGG.Examples.Sl3.JantzenLayers
import BGG.Jantzen.GlobalLayerForms
import BGG.Examples.Sl3.OrbitCoordinates

/-! Composition tables obtained from actual Jantzen submodules and quotients. -/
noncomputable section
namespace BGG.Examples.Sl3
open LieAlgebra.IsKilling BGG.Weight BGG.Jantzen.Deformation
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
local instance : IsNoetherianRing (UniversalEnvelopingAlgebra ℂ Algebra) := BGG.enveloping_isNoetherianRing

/-- Actual Verma composition coefficients on the six genuine orbit weights. -/
def vermaMultiplicity (lam : cartan →ₗ[ℂ] ℂ) (i j : Fin 6) : ℤ :=
  BGG.characterMultiplicity cartan standardBase
    (BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam i)) (orbitWeight lam j)

/-- Composition coefficients of actual Jantzen subquotients. -/
def layerMultiplicity (lam : cartan →ₗ[ℂ] ℂ) (i : Fin 6) (n : ℕ) (j : Fin 6) : ℤ :=
  BGG.characterMultiplicity cartan standardBase
    (((BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam i)).submodule
      (reducedFiltration cartan standardBase (orbitWeight lam i) n)).quotient
      ((reducedFiltration cartan standardBase (orbitWeight lam i) (n+1)).comap
        (reducedFiltration cartan standardBase (orbitWeight lam i) n).subtype)) (orbitWeight lam j)

/-- Multiplicities in actual filtration submodules are nonnegative. -/
theorem jantzenMultiplicity_nonneg (lam : cartan →ₗ[ℂ] ℂ) (i : Fin 6) (n : ℕ)
    (ν : cartan →ₗ[ℂ] ℂ) : 0 ≤ jantzenMultiplicity lam i n ν :=
  BGG.characterMultiplicity_nonneg cartan standardBase _ ν

/-- Actual inclusions of the descending filtration give decreasing multiplicities. -/
theorem jantzenMultiplicity_antitone (lam : cartan →ₗ[ℂ] ℂ) (i : Fin 6)
    (ν : cartan →ₗ[ℂ] ℂ) : Antitone (fun n => jantzenMultiplicity lam i n ν) := by
  intro m n hmn
  let f := Submodule.inclusion (reducedFiltration_antitone cartan standardBase (orbitWeight lam i) hmn)
  exact BGG.characterMultiplicity_le_of_injective cartan standardBase _ _ f
    (Submodule.inclusion_injective _) ν

/-- An actual layer coefficient is the difference of two consecutive submodule coefficients. -/
theorem layerMultiplicity_eq_sub (lam : cartan →ₗ[ℂ] ℂ) (i : Fin 6) (n : ℕ) (j : Fin 6) :
    layerMultiplicity lam i n j =
      jantzenMultiplicity lam i n (orbitWeight lam j) - jantzenMultiplicity lam i (n+1) (orbitWeight lam j) := by
  let hO := (BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam i)).submodule
    (reducedFiltration cartan standardBase (orbitWeight lam i) n)
  let Q := (reducedFiltration cartan standardBase (orbitWeight lam i) (n+1)).comap
    (reducedFiltration cartan standardBase (orbitWeight lam i) n).subtype
  have ha := congrArg (fun c => c (orbitWeight lam j))
    (BGG.characterMultiplicity_submodule_add_quotient cartan standardBase hO Q)
  have he := BGG.ProjectiveMultiplicity.characterMultiplicity_equiv cartan standardBase
    (hO.submodule Q)
    ((BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam i)).submodule
      (reducedFiltration cartan standardBase (orbitWeight lam i) (n+1)))
    (Submodule.comapSubtypeEquivOfLe
      (reducedFiltration_antitone cartan standardBase (orbitWeight lam i) (Nat.le_succ n)))
  rw [he] at ha
  simp only [Finsupp.add_apply] at ha
  change jantzenMultiplicity lam i n (orbitWeight lam j) =
    jantzenMultiplicity lam i (n+1) (orbitWeight lam j) + layerMultiplicity lam i n j at ha
  omega

/-- The unique actual simple head contributes exactly the diagonal coefficient. -/
theorem vermaMultiplicity_eq_head_add {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i j : Fin 6) :
    vermaMultiplicity lam i j = jantzenMultiplicity lam i 1 (orbitWeight lam j) + if i=j then 1 else 0 := by
  let hO := BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam i)
  let J := reducedFiltration cartan standardBase (orbitWeight lam i) 1
  have ha := congrArg (fun c => c (orbitWeight lam j))
    (BGG.characterMultiplicity_submodule_add_quotient cartan standardBase hO J)
  have he := BGG.ProjectiveMultiplicity.characterMultiplicity_equiv cartan standardBase
    (hO.quotient J) (BGG.Verma.simpleQuotient_isInCategoryO cartan standardBase (orbitWeight lam i))
    (firstQuotientEquiv cartan standardBase (orbitWeight lam i))
  rw [he,BGG.characterMultiplicity_simple] at ha
  simp only [Finsupp.add_apply,Finsupp.single_apply] at ha
  simpa only [vermaMultiplicity,jantzenMultiplicity,hO,J,(orbitWeight_injective hlam).eq_iff] using ha

/-- All six actual Weyl lengths are at most three. -/
theorem sixLength_le_three (i : Fin 6) : sixLength i ≤ 3 := by
  fin_cases i <;> decide

/-- Three positive actual submodules exhaust the character-multiplicity sum. -/
theorem jantzenMultiplicity_sum_three {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i j : Fin 6) :
    jantzenMultiplicity lam i 1 (orbitWeight lam j) + jantzenMultiplicity lam i 2 (orbitWeight lam j) +
      jantzenMultiplicity lam i 3 (orbitWeight lam j) = wallSumTable (fun k => vermaMultiplicity lam k j) i := by
  have hN : ∀ n, 4 ≤ n → reducedFiltration cartan standardBase (orbitWeight lam i) n = ⊥ := by
    intro n hn
    exact (actual_jantzen_eq_bot_iff hlam i n).mpr (lt_of_le_of_lt (sixLength_le_three i) (by omega))
  have hs := actual_jantzen_multiplicity_sum hlam i 4 hN (orbitWeight lam j)
  have hz := jantzenMultiplicity_eq_zero_of_eq_bot lam i 4 (hN 4 le_rfl) (orbitWeight lam j)
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hz,add_zero,vermaMultiplicity] using hs

/-- The antidominant actual Verma module has just its own simple composition factor. -/
theorem vermaMultiplicity_identity {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (j : Fin 6) :
    vermaMultiplicity lam 0 j = if j=0 then 1 else 0 := by
  rw [vermaMultiplicity_eq_head_add hlam]
  have hz := jantzenMultiplicity_eq_zero_of_eq_bot lam 0 1
    ((actual_jantzen_eq_bot_iff hlam 0 1).mpr (by decide)) (orbitWeight lam j)
  rw [hz,zero_add]
  simp only [eq_comm]

/-- Each length-one Verma has its own head and the antidominant simple, once each. -/
theorem vermaMultiplicity_length_one {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i j : Fin 6) (hi : sixLength i=1) :
    vermaMultiplicity lam i j = (if j=0 then 1 else 0) + if i=j then 1 else 0 := by
  have hz2 := jantzenMultiplicity_eq_zero_of_eq_bot lam i 2
    ((actual_jantzen_eq_bot_iff hlam i 2).mpr (by omega)) (orbitWeight lam j)
  have hz3 := jantzenMultiplicity_eq_zero_of_eq_bot lam i 3
    ((actual_jantzen_eq_bot_iff hlam i 3).mpr (by omega)) (orbitWeight lam j)
  have hs := jantzenMultiplicity_sum_three hlam i j
  rw [hz2,hz3,add_zero,add_zero] at hs
  have he : wallSumTable (fun k => vermaMultiplicity lam k j) i = vermaMultiplicity lam 0 j := by
    fin_cases i <;> norm_num [sixLength] at hi
    all_goals rfl
  rw [he,vermaMultiplicity_identity hlam] at hs
  rw [vermaMultiplicity_eq_head_add hlam,hs]

/-- The two positive submodules in each length-two case have the displayed actual coefficients. -/
theorem jantzenMultiplicity_length_two {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i j : Fin 6) (hi : sixLength i=2) :
    jantzenMultiplicity lam i 1 (orbitWeight lam j) = (if j<3 then 1 else 0) ∧
      jantzenMultiplicity lam i 2 (orbitWeight lam j) = (if j=0 then 1 else 0) := by
  have hz3 := jantzenMultiplicity_eq_zero_of_eq_bot lam i 3
    ((actual_jantzen_eq_bot_iff hlam i 3).mpr (by omega)) (orbitWeight lam j)
  have hs := jantzenMultiplicity_sum_three hlam i j
  rw [hz3,add_zero] at hs
  have he : wallSumTable (fun k => vermaMultiplicity lam k j) i =
      vermaMultiplicity lam 1 j + vermaMultiplicity lam 2 j := by
    fin_cases i <;> norm_num [sixLength] at hi
    all_goals rfl
  rw [he,vermaMultiplicity_length_one hlam 1 j (by decide),
    vermaMultiplicity_length_one hlam 2 j (by decide)] at hs
  have hn1 := jantzenMultiplicity_nonneg lam i 1 (orbitWeight lam j)
  have hn2 := jantzenMultiplicity_nonneg lam i 2 (orbitWeight lam j)
  have hle := jantzenMultiplicity_antitone lam i (orbitWeight lam j) (show 1≤2 by omega)
  have hb (n : ℕ) (hn : n≤2) : jantzenMultiplicity lam i n (orbitWeight lam 0) = 1 := by
    have h0 : orbitWeight lam 0 = lam := by simp [orbitWeight,weylElement,BGG.Center.dotAction]
    rw [h0,jantzenMultiplicity_bottom hlam]
    simp only [(actual_jantzen_ne_bot_iff hlam i n).mpr (by omega),ite_false]
  fin_cases j <;> norm_num at hs hn1 hn2 hle ⊢
  · exact ⟨hb 1 (by omega),hb 2 (by omega)⟩
  all_goals omega

/-- Each length-two actual Verma has its own head and the three lower simples, once each. -/
theorem vermaMultiplicity_length_two {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i j : Fin 6) (hi : sixLength i=2) :
    vermaMultiplicity lam i j = (if j<3 then 1 else 0) + if i=j then 1 else 0 := by
  rw [vermaMultiplicity_eq_head_add hlam,(jantzenMultiplicity_length_two hlam i j hi).1]

/-- Complete composition table for the five actual Verma modules of length at most two. -/
theorem vermaMultiplicity_first_five {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i j : Fin 6) (hi : i<5) :
    vermaMultiplicity lam i j = if j=i ∨ sixLength j < sixLength i then 1 else 0 := by
  fin_cases i <;> norm_num at hi
  · change vermaMultiplicity lam 0 j = _
    rw [vermaMultiplicity_identity hlam]
    fin_cases j <;> norm_num [sixLength]
  · change vermaMultiplicity lam 1 j = _
    rw [vermaMultiplicity_length_one hlam 1 j (by decide)]
    fin_cases j <;> norm_num [sixLength]
  · change vermaMultiplicity lam 2 j = _
    rw [vermaMultiplicity_length_one hlam 2 j (by decide)]
    fin_cases j <;> norm_num [sixLength]
  · change vermaMultiplicity lam 3 j = _
    rw [vermaMultiplicity_length_two hlam 3 j (by decide)]
    fin_cases j <;> norm_num [sixLength]
  · change vermaMultiplicity lam 4 j = _
    rw [vermaMultiplicity_length_two hlam 4 j (by decide)]
    fin_cases j <;> norm_num [sixLength]

/-- The zeroth actual filtration term has the Verma module's multiplicities. -/
theorem jantzenMultiplicity_zero (lam : cartan →ₗ[ℂ] ℂ) (i j : Fin 6) :
    jantzenMultiplicity lam i 0 (orbitWeight lam j) = vermaMultiplicity lam i j := by
  unfold jantzenMultiplicity
  have he : (reducedFiltration cartan standardBase (orbitWeight lam i) 0) ≃ₗ[UniversalEnvelopingAlgebra ℂ Algebra]
      BGG.Verma.Space cartan standardBase (orbitWeight lam i) :=
    (LinearEquiv.ofEq _ _ (reducedFiltration_zero cartan standardBase (orbitWeight lam i))).trans Submodule.topEquiv
  exact congrArg (fun c => c (orbitWeight lam j))
    (BGG.ProjectiveMultiplicity.characterMultiplicity_equiv cartan standardBase _ _ he)

/-- Actual positive-submodule coefficients for the first five Verma modules. -/
theorem jantzenMultiplicity_first_five {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i j : Fin 6) (hi : i<5) (n : ℕ) (hn : 0<n) :
    jantzenMultiplicity lam i n (orbitWeight lam j) =
      if n + sixLength j ≤ sixLength i then 1 else 0 := by
  by_cases hterm : sixLength i < n
  · rw [jantzenMultiplicity_eq_zero_of_eq_bot lam i n
      ((actual_jantzen_eq_bot_iff hlam i n).mpr hterm)]
    simp only [show ¬ n + sixLength j ≤ sixLength i by omega,ite_false]
  have hni : n ≤ sixLength i := by omega
  have h2 : sixLength i ≤ 2 := (by decide : ∀ k : Fin 6, k<5 → sixLength k≤2) i hi
  have hn12 : n=1 ∨ n=2 := by omega
  rcases hn12 with rfl | rfl
  · by_cases hlen : sixLength i=2
    · rw [(jantzenMultiplicity_length_two hlam i j hlen).1,hlen]
      fin_cases j <;> norm_num [sixLength]
    · have hlen1 : sixLength i=1 := by omega
      have hv := vermaMultiplicity_length_one hlam i j hlen1
      rw [vermaMultiplicity_eq_head_add hlam] at hv
      have he : jantzenMultiplicity lam i 1 (orbitWeight lam j) = if j=0 then 1 else 0 := by omega
      rw [he,hlen1]
      fin_cases j <;> norm_num [sixLength]
  · have hlen : sixLength i=2 := by omega
    rw [(jantzenMultiplicity_length_two hlam i j hlen).2,hlen]
    fin_cases j <;> norm_num [sixLength]

/-- Genuine quotient-layer multiplicities in all five length-at-most-two Verma modules. -/
theorem layerMultiplicity_first_five {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i j : Fin 6) (hi : i<5) (n : ℕ) :
    layerMultiplicity lam i n j = if (n=0 ∧ j=i) ∨ (0<n ∧ n+sixLength j=sixLength i) then 1 else 0 := by
  rw [layerMultiplicity_eq_sub]
  by_cases hn : n=0
  · subst n
    rw [jantzenMultiplicity_zero,vermaMultiplicity_eq_head_add hlam]
    simp only [Nat.lt_irrefl,false_and,or_false,true_and,Nat.zero_add]
    split_ifs <;> omega
  · have hnpos : 0<n := by omega
    rw [jantzenMultiplicity_first_five hlam i j hi n hnpos,
      jantzenMultiplicity_first_five hlam i j hi (n+1) (by omega)]
    simp only [hn,false_and,false_or,hnpos,true_and]
    split_ifs <;> omega
/-- An actual embedding with equal weight dimensions preserves the composition coefficient at that weight. -/
theorem vermaMultiplicity_eq_of_weight_eq (lam : cartan →ₗ[ℂ] ℂ) (i k j : Fin 6)
    (hemb : BGG.Verma.Embeds cartan standardBase (orbitWeight lam i) (orbitWeight lam k))
    (hw : BGG.formalCharacter cartan (BGG.Verma.Space cartan standardBase (orbitWeight lam i)) (orbitWeight lam j) =
      BGG.formalCharacter cartan (BGG.Verma.Space cartan standardBase (orbitWeight lam k)) (orbitWeight lam j)) :
    vermaMultiplicity lam i j = vermaMultiplicity lam k j := by
  obtain ⟨f,hf⟩ := hemb
  let hO := BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam k)
  let hI := BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam i)
  let e := LinearEquiv.ofInjective f hf
  have hc := congrFun (BGG.formalCharacter_eq_of_equiv (H:=cartan) e) (orbitWeight lam j)
  have ha := congrFun (hO.formalCharacter_submodule_add_quotient cartan standardBase f.range) (orbitWeight lam j)
  simp only [Pi.add_apply] at ha
  have hz : BGG.formalCharacter cartan ((BGG.Verma.Space cartan standardBase (orbitWeight lam k)) ⧸ f.range)
      (orbitWeight lam j) = 0 := by omega
  have hbound := BGG.characterMultiplicity_le_weight_character cartan standardBase (hO.quotient f.range) (orbitWeight lam j)
  have hnon := BGG.characterMultiplicity_nonneg cartan standardBase (hO.quotient f.range) (orbitWeight lam j)
  rw [hz] at hbound
  have hq : BGG.characterMultiplicity cartan standardBase (hO.quotient f.range) (orbitWeight lam j) = 0 := by omega
  have he := BGG.ProjectiveMultiplicity.characterMultiplicity_equiv cartan standardBase hI (hO.submodule f.range) e
  have hm := congrArg (fun c => c (orbitWeight lam j))
    (BGG.characterMultiplicity_submodule_add_quotient cartan standardBase hO f.range)
  rw [← he] at hm
  simp only [Finsupp.add_apply,hq,add_zero] at hm
  exact hm.symm

/-- All six actual Verma modules are multiplicity free on their genuine dot-orbit composition factors. -/
theorem vermaMultiplicity_table {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i j : Fin 6) :
    vermaMultiplicity lam i j = if j=i ∨ sixLength j < sixLength i then 1 else 0 := by
  by_cases hi : i<5
  · exact vermaMultiplicity_first_five hlam i j hi
  have hi5 : i=5 := by omega
  subst i
  have hfirst : vermaMultiplicity lam 5 1 = 1 := by
    have he := vermaMultiplicity_eq_of_weight_eq lam 3 5 1
      ((embedding_table hlam 3 5).mpr (Or.inr (by decide)))
      (by simpa only [BGG.formalCharacter] using congrArg (fun n : ℕ => (n : ℤ)) (verma_weight_top_eq_st hlam).symm)
    rw [← he,vermaMultiplicity_first_five hlam 3 1 (by decide)]
    decide
  have hsecond : vermaMultiplicity lam 5 2 = 1 := by
    have he := vermaMultiplicity_eq_of_weight_eq lam 4 5 2
      ((embedding_table hlam 4 5).mpr (Or.inr (by decide)))
      (by simpa only [BGG.formalCharacter] using congrArg (fun n : ℕ => (n : ℤ)) (verma_weight_top_eq_ts hlam).symm)
    rw [← he,vermaMultiplicity_first_five hlam 4 2 (by decide)]
    decide
  have h0 : vermaMultiplicity lam 5 0 = 1 := by
    have hz : orbitWeight lam 0 = lam := by simp [orbitWeight,weylElement,BGG.Center.dotAction]
    unfold vermaMultiplicity
    rw [hz]
    exact BGG.Verma.regularAntidominant_compositionMultiplicity_eq_one cartan standardBase hlam (weylElement 5)
  have h5 : vermaMultiplicity lam 5 5 = 1 := BGG.Verma.characterMultiplicity_highest cartan standardBase (orbitWeight lam 5)
  have hmiddle (j : Fin 6) (hj : j=3 ∨ j=4) : vermaMultiplicity lam 5 j=1 := by
    have hs := jantzenMultiplicity_sum_three hlam 5 j
    have hn1 := jantzenMultiplicity_nonneg lam 5 1 (orbitWeight lam j)
    have hn2 := jantzenMultiplicity_nonneg lam 5 2 (orbitWeight lam j)
    have hn3 := jantzenMultiplicity_nonneg lam 5 3 (orbitWeight lam j)
    have hhead := vermaMultiplicity_eq_head_add hlam 5 j
    have hpos := (composition_support_table hlam j 5).mpr (Or.inr (by rcases hj with rfl|rfl <;> decide))
    change 0<vermaMultiplicity lam 5 j at hpos
    change _ = vermaMultiplicity lam 0 j + vermaMultiplicity lam 3 j + vermaMultiplicity lam 4 j at hs
    rw [vermaMultiplicity_first_five hlam 0 j (by decide),
      vermaMultiplicity_first_five hlam 3 j (by decide),
      vermaMultiplicity_first_five hlam 4 j (by decide)] at hs
    rcases hj with rfl|rfl
    all_goals norm_num [sixLength] at hs hhead
    all_goals omega
  fin_cases j
  · simpa [sixLength] using h0
  · simpa [sixLength] using hfirst
  · simpa [sixLength] using hsecond
  · simpa [sixLength] using hmiddle 3 (Or.inl rfl)
  · simpa [sixLength] using hmiddle 4 (Or.inr rfl)
  · simpa [sixLength] using h5
/-- Positive-submodule coefficients for the actual longest Verma filtration. -/
theorem jantzenMultiplicity_longest {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (j : Fin 6) (n : ℕ) (hn : 0<n) :
    jantzenMultiplicity lam 5 n (orbitWeight lam j) = if n + sixLength j ≤ 3 then 1 else 0 := by
  by_cases hterm : 3<n
  · rw [jantzenMultiplicity_eq_zero_of_eq_bot lam 5 n
      ((actual_jantzen_eq_bot_iff hlam 5 n).mpr hterm)]
    simp only [show ¬n+sixLength j≤3 by omega,ite_false]
  have hsum := jantzenMultiplicity_sum_three hlam 5 j
  change _ = vermaMultiplicity lam 0 j + vermaMultiplicity lam 3 j + vermaMultiplicity lam 4 j at hsum
  rw [vermaMultiplicity_table hlam 0 j,vermaMultiplicity_table hlam 3 j,
    vermaMultiplicity_table hlam 4 j] at hsum
  have hhead := vermaMultiplicity_eq_head_add hlam 5 j
  rw [vermaMultiplicity_table hlam 5 j] at hhead
  have h12 := jantzenMultiplicity_antitone lam 5 (orbitWeight lam j) (show 1≤2 by omega)
  have h23 := jantzenMultiplicity_antitone lam 5 (orbitWeight lam j) (show 2≤3 by omega)
  have hn1 := jantzenMultiplicity_nonneg lam 5 1 (orbitWeight lam j)
  have hn2 := jantzenMultiplicity_nonneg lam 5 2 (orbitWeight lam j)
  have hn3 := jantzenMultiplicity_nonneg lam 5 3 (orbitWeight lam j)
  have hn123 : n=1 ∨ n=2 ∨ n=3 := by omega
  rcases hn123 with rfl|rfl|rfl
  all_goals fin_cases j <;> norm_num [sixLength] at hsum hhead h12 h23 hn1 hn2 hn3 ⊢ <;> omega

/-- Positive-submodule composition coefficients of all six actual Jantzen filtrations. -/
theorem jantzenMultiplicity_table {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i j : Fin 6) (n : ℕ) (hn : 0<n) :
    jantzenMultiplicity lam i n (orbitWeight lam j) = if n + sixLength j ≤ sixLength i then 1 else 0 := by
  by_cases hi : i<5
  · exact jantzenMultiplicity_first_five hlam i j hi n hn
  have hi5 : i=5 := by omega
  subst i
  exact jantzenMultiplicity_longest hlam j n hn

/-- The complete quotient-layer composition table, for the actual six Verma modules and all degrees. -/
theorem layerMultiplicity_table {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i j : Fin 6) (n : ℕ) :
    layerMultiplicity lam i n j = if (n=0 ∧ j=i) ∨ (0<n ∧ n+sixLength j=sixLength i) then 1 else 0 := by
  rw [layerMultiplicity_eq_sub]
  by_cases hn : n=0
  · subst n
    rw [jantzenMultiplicity_zero,vermaMultiplicity_eq_head_add hlam]
    simp only [Nat.lt_irrefl,false_and,or_false,true_and,Nat.zero_add]
    split_ifs <;> omega
  · have hnpos : 0<n := by omega
    rw [jantzenMultiplicity_table hlam i j n hnpos,
      jantzenMultiplicity_table hlam i j (n+1) (by omega)]
    simp only [hn,false_and,false_or,hnpos,true_and]
    split_ifs <;> omega

/-- Every composition coefficient of any of the six actual Verma modules is at most one. -/
theorem verma_characterMultiplicity_le_one {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6) (ν : cartan →ₗ[ℂ] ℂ) :
    BGG.characterMultiplicity cartan standardBase
      (BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam i)) ν ≤ 1 := by
  by_cases hp : 0 < BGG.characterMultiplicity cartan standardBase
      (BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam i)) ν
  · obtain ⟨w,hw⟩ := BGG.Verma.exists_dotAction_of_characterMultiplicity_pos cartan standardBase (orbitWeight lam i) ν hp
    obtain ⟨j,hj⟩ := weylElement_surjective (w*weylElement i)
    have he : orbitWeight lam j = ν := by
      rw [orbitWeight,hj]
      change BGG.Center.dotAction cartan standardBase (w.val*(weylElement i).val) lam = _
      rw [BGG.Center.dotAction_mul]
      exact hw
    rw [← he]
    change vermaMultiplicity lam i j ≤ 1
    rw [vermaMultiplicity_table hlam]
    split_ifs <;> omega
  · omega

/-- No additional simple label occurs outside the actual six dot-orbit weights. -/
theorem verma_characterMultiplicity_eq_zero_off_orbit {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6) (ν : cartan →ₗ[ℂ] ℂ)
    (hν : ∀ j : Fin 6, ν ≠ orbitWeight lam j) :
    BGG.characterMultiplicity cartan standardBase
      (BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam i)) ν = 0 := by
  have hn := BGG.characterMultiplicity_nonneg cartan standardBase
    (BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam i)) ν
  by_contra hz
  have hp : 0 < BGG.characterMultiplicity cartan standardBase
      (BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam i)) ν := by omega
  obtain ⟨w,hw⟩ := BGG.Verma.exists_dotAction_of_characterMultiplicity_pos cartan standardBase (orbitWeight lam i) ν hp
  obtain ⟨j,hj⟩ := weylElement_surjective (w*weylElement i)
  apply hν j
  rw [orbitWeight,hj]
  change ν = BGG.Center.dotAction cartan standardBase (w.val*(weylElement i).val) lam
  rw [BGG.Center.dotAction_mul]
  exact hw.symm
/-- Each genuine quotient layer belongs to the actual category O. -/
theorem actualLayer_isInCategoryO (lam : cartan →ₗ[ℂ] ℂ) (i : Fin 6) (n : ℕ) :
    BGG.IsInCategoryO ℂ Algebra cartan (BGG.Lie.RootTriangular.nPos cartan standardBase)
      (ActualLayer cartan standardBase (orbitWeight lam i) n) :=
  ((BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam i)).submodule
    (reducedFiltration cartan standardBase (orbitWeight lam i) n)).quotient _

/-- Every actual layer coefficient is bounded by the corresponding coefficient of the whole Verma module. -/
theorem actualLayer_characterMultiplicity_le_verma (lam : cartan →ₗ[ℂ] ℂ)
    (i : Fin 6) (n : ℕ) (ν : cartan →ₗ[ℂ] ℂ) :
    BGG.characterMultiplicity cartan standardBase (actualLayer_isInCategoryO lam i n) ν ≤
      BGG.characterMultiplicity cartan standardBase
        (BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam i)) ν := by
  let J := reducedFiltration cartan standardBase (orbitWeight lam i) n
  let Q := (reducedFiltration cartan standardBase (orbitWeight lam i) (n+1)).comap J.subtype
  let hO := BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam i)
  have hc := BGG.characterMultiplicity_le_of_injective cartan standardBase (hO.submodule J) hO
    J.subtype Subtype.val_injective ν
  have ha := congrArg (fun c => c ν)
    (BGG.characterMultiplicity_submodule_add_quotient cartan standardBase (hO.submodule J) Q)
  have hn := BGG.characterMultiplicity_nonneg cartan standardBase ((hO.submodule J).submodule Q) ν
  simp only [Finsupp.add_apply] at ha
  change BGG.characterMultiplicity cartan standardBase ((hO.submodule J).quotient Q) ν ≤ _
  omega

/-- The actual six Jantzen quotient layers are multiplicity free at every simple label. -/
theorem actualLayer_characterMultiplicity_le_one {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6) (n : ℕ) (ν : cartan →ₗ[ℂ] ℂ) :
    BGG.characterMultiplicity cartan standardBase (actualLayer_isInCategoryO lam i n) ν ≤ 1 :=
  (actualLayer_characterMultiplicity_le_verma lam i n ν).trans (verma_characterMultiplicity_le_one hlam i ν)

/-- No simple label outside the actual dot orbit occurs in any actual quotient layer. -/
theorem actualLayer_characterMultiplicity_eq_zero_off_orbit {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6) (n : ℕ) (ν : cartan →ₗ[ℂ] ℂ)
    (hν : ∀ j : Fin 6, ν ≠ orbitWeight lam j) :
    BGG.characterMultiplicity cartan standardBase (actualLayer_isInCategoryO lam i n) ν = 0 := by
  have hle := actualLayer_characterMultiplicity_le_verma lam i n ν
  rw [verma_characterMultiplicity_eq_zero_off_orbit hlam i ν hν] at hle
  exact le_antisymm hle (BGG.characterMultiplicity_nonneg cartan standardBase (actualLayer_isInCategoryO lam i n) ν)
end BGG.Examples.Sl3








