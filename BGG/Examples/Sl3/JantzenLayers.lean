import BGG.Examples.Sl3.JantzenWalls
import BGG.Verma.SubmoduleMultiplicity
import BGG.CategoryO.MultiplicitySums

/-! Exact lengths and composition sums of the six genuine Jantzen filtrations. -/
noncomputable section
namespace BGG.Examples.Sl3
open LieAlgebra.IsKilling BGG.Weight BGG.Jantzen.Deformation
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
local instance : IsNoetherianRing (UniversalEnvelopingAlgebra ℂ Algebra) := BGG.enveloping_isNoetherianRing

/-- Actual composition multiplicity in the nth Jantzen submodule of a displayed Verma module. -/
def jantzenMultiplicity (lam : cartan →ₗ[ℂ] ℂ) (i : Fin 6) (n : ℕ)
    (ν : cartan →ₗ[ℂ] ℂ) : ℤ :=
  BGG.characterMultiplicity cartan standardBase
    ((BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam i)).submodule
      (reducedFiltration cartan standardBase (orbitWeight lam i) n)) ν

/-- The finite sum formula also holds for genuine composition multiplicities. -/
theorem actual_jantzen_multiplicity_sum {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6)
    (N : ℕ) (hN : ∀ n, N ≤ n → reducedFiltration cartan standardBase (orbitWeight lam i) n = ⊥)
    (ν : cartan →ₗ[ℂ] ℂ) :
    (∑ n ∈ Finset.range N, jantzenMultiplicity lam i (n+1) ν) =
      wallSumTable (fun j => BGG.characterMultiplicity cartan standardBase
        (BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam j)) ν) i := by
  let M (n : Fin N) := reducedFiltration cartan standardBase (orbitWeight lam i) (n.val+1)
  let V (a : PositiveWall cartan standardBase (orbitWeight lam i)) :=
    BGG.Verma.Space cartan standardBase (wallReflectedWeight cartan standardBase (orbitWeight lam i) a)
  have hM (n : Fin N) := (BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam i)).submodule (M n)
  have hV (a : PositiveWall cartan standardBase (orbitWeight lam i)) :=
    BGG.Verma.isInCategoryO cartan standardBase (wallReflectedWeight cartan standardBase (orbitWeight lam i) a)
  have hs := BGG.characterMultiplicity_sum_eq_of_character_sum_eq cartan standardBase
    (fun n : Fin N => ↥(M n)) V hM hV (by
      change (∑ n : Fin N, BGG.formalCharacter cartan
        (reducedFiltration cartan standardBase (orbitWeight lam i) (n.val+1))) =
          ∑ a : PositiveWall cartan standardBase (orbitWeight lam i),
            BGG.Verma.formalCharacter cartan standardBase (wallReflectedWeight cartan standardBase (orbitWeight lam i) a)
      rw [Fin.sum_univ_eq_sum_range (fun n => BGG.formalCharacter cartan (reducedFiltration cartan standardBase (orbitWeight lam i) (n+1))) N]
      exact
        actual_character_sum_of_bound cartan standardBase (orbitWeight lam i) N hN)
  have he := congrArg (fun c => c ν) hs
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply] at he
  change (∑ n : Fin N, jantzenMultiplicity lam i (n.val+1) ν) = _ at he
  rw [Fin.sum_univ_eq_sum_range (fun n => jantzenMultiplicity lam i (n+1) ν) N] at he
  rw [he]
  rw [← (positiveWallEquiv hlam i).sum_comp (fun a =>
    BGG.characterMultiplicity cartan standardBase (hV a) ν)]
  change (∑ r : {r : Fin 3 // sixLength (reflectionLeftIndex r i) < sixLength i},
    BGG.characterMultiplicity cartan standardBase (BGG.Verma.isInCategoryO cartan standardBase
      (wallReflectedWeight cartan standardBase (orbitWeight lam i) (positiveWallEquiv hlam i r))) ν) = _
  calc
    _ = ∑ r : {r : Fin 3 // sixLength (reflectionLeftIndex r i) < sixLength i},
        BGG.characterMultiplicity cartan standardBase (BGG.Verma.isInCategoryO cartan standardBase
          (orbitWeight lam (reflectionLeftIndex r.val i))) ν := by
      apply Finset.sum_congr rfl
      intro r _
      exact congrArg (fun χ => BGG.characterMultiplicity cartan standardBase
        (BGG.Verma.isInCategoryO cartan standardBase χ) ν) (wallReflectedWeight_index hlam i r)
    _ = _ := sum_reflectionDescents (fun j => BGG.characterMultiplicity cartan standardBase
      (BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam j)) ν) i

/-- A zero actual filtration submodule has zero composition multiplicities. -/
theorem jantzenMultiplicity_eq_zero_of_eq_bot (lam : cartan →ₗ[ℂ] ℂ) (i : Fin 6) (n : ℕ)
    (hn : reducedFiltration cartan standardBase (orbitWeight lam i) n = ⊥)
    (ν : cartan →ₗ[ℂ] ℂ) : jantzenMultiplicity lam i n ν = 0 := by
  haveI : Subsingleton (reducedFiltration cartan standardBase (orbitWeight lam i) n) := by
    rw [hn]; infer_instance
  have hc : BGG.formalCharacter cartan (reducedFiltration cartan standardBase (orbitWeight lam i) n) = 0 := by
    funext χ
    simp [BGG.formalCharacter, BGG.weightCharacter, Module.finrank_zero_of_subsingleton]
  unfold jantzenMultiplicity BGG.characterMultiplicity
  have hz : (⟨BGG.formalCharacter cartan (reducedFiltration cartan standardBase (orbitWeight lam i) n),
      ((BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam i)).submodule _).formalCharacter_mem_characterLattice cartan standardBase⟩ : BGG.characterLattice cartan standardBase) = 0 := Subtype.ext hc
  rw [hz, map_zero]
  rfl

/-- The antidominant multiplicity detects whether the actual filtration submodule is nonzero. -/
theorem jantzenMultiplicity_bottom {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6) (n : ℕ) :
    jantzenMultiplicity lam i n lam =
      if reducedFiltration cartan standardBase (orbitWeight lam i) n = ⊥ then 0 else 1 := by
  split_ifs with hn
  · exact jantzenMultiplicity_eq_zero_of_eq_bot lam i n hn lam
  · exact BGG.Verma.regularAntidominant_submodule_multiplicity cartan standardBase hlam
      (weylElement i) _ hn

/-- The sum of antidominant multiplicities is exactly the actual Weyl length. -/
theorem actual_jantzen_bottom_sum {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6)
    (N : ℕ) (hN : ∀ n, N ≤ n → reducedFiltration cartan standardBase (orbitWeight lam i) n = ⊥) :
    (∑ n ∈ Finset.range N, jantzenMultiplicity lam i (n+1) lam) = (sixLength i : ℤ) := by
  rw [actual_jantzen_multiplicity_sum hlam i N hN lam]
  have hb (j : Fin 6) : BGG.characterMultiplicity cartan standardBase
      (BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam j)) lam = 1 :=
    BGG.Verma.regularAntidominant_compositionMultiplicity_eq_one cartan standardBase hlam (weylElement j)
  simp_rw [hb]
  fin_cases i <;> norm_num [wallSumTable, sixLength]

/-- The actual six filtrations have precisely their Weyl length many nonzero positive terms. -/
theorem actual_jantzen_ne_bot_iff {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6) (n : ℕ) :
    reducedFiltration cartan standardBase (orbitWeight lam i) n ≠ ⊥ ↔ n ≤ sixLength i := by
  let J := reducedFiltration cartan standardBase (orbitWeight lam i)
  obtain ⟨N,hN,hterm,_⟩ := actual_character_sum cartan standardBase (orbitWeight lam i)
  have hex : ∃ k, J k = ⊥ := ⟨N,hterm N le_rfl⟩
  let k := Nat.find hex
  have hk : J k = ⊥ := Nat.find_spec hex
  have hkN : k ≤ N := Nat.find_min' hex (hterm N le_rfl)
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    have hz : (⊤ : Submodule (UniversalEnvelopingAlgebra ℂ Algebra)
        (BGG.Verma.Space cartan standardBase (orbitWeight lam i))) = ⊥ := by
      simpa only [hk0,J,reducedFiltration_zero] using hk
    exact top_ne_bot hz
  have hiff (m : ℕ) : J m ≠ ⊥ ↔ m < k := by
    constructor
    · intro hm
      by_contra hmk
      have hmle := reducedFiltration_antitone cartan standardBase (orbitWeight lam i)
        (show k ≤ m by omega)
      exact hm (le_bot_iff.mp (hk ▸ hmle))
    · exact fun hm => Nat.find_min hex hm
  have he (m : ℕ) : jantzenMultiplicity lam i (m+1) lam = if m < k-1 then 1 else 0 := by
    rw [jantzenMultiplicity_bottom hlam]
    by_cases hm : m < k-1
    · have hne := (hiff (m+1)).mpr (by omega)
      change (if J (m+1) = ⊥ then 0 else 1) = _
      simp [hne,hm]
    · have hz : J (m+1) = ⊥ := by
        by_contra hz
        have := (hiff (m+1)).mp hz
        omega
      change (if J (m+1) = ⊥ then 0 else 1) = _
      simp [hz,hm]
  have hs := actual_jantzen_bottom_sum hlam i N hterm
  simp_rw [he] at hs
  rw [Finset.sum_boole] at hs
  have hf : (Finset.range N).filter (fun m => m < k-1) = Finset.range (k-1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf,Finset.card_range] at hs
  have hlen : k-1 = sixLength i := by exact_mod_cast hs
  change J n ≠ ⊥ ↔ _
  rw [hiff]
  omega

/-- The exact terminal index is one more than the actual Weyl length. -/
theorem actual_jantzen_eq_bot_iff {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6) (n : ℕ) :
    reducedFiltration cartan standardBase (orbitWeight lam i) n = ⊥ ↔ sixLength i < n := by
  have h := actual_jantzen_ne_bot_iff hlam i n
  constructor
  · intro he
    by_contra hle
    exact (h.mpr (by omega)) he
  · intro hlt
    by_contra hne
    have := h.mp hne
    omega
end BGG.Examples.Sl3







