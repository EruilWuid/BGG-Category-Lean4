import BGG.Examples.Sl3.JantzenLayerTable
import BGG.CategoryO.ContravariantSemisimple

/-! Semisimplicity of the genuine six A2 Jantzen quotient filtrations. -/
noncomputable section
namespace BGG.Examples.Sl3
open LieAlgebra.IsKilling BGG.Weight BGG.Jantzen.Deformation
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
local instance : IsNoetherianRing (UniversalEnvelopingAlgebra ℂ Algebra) := BGG.enveloping_isNoetherianRing

/-- Every actual quotient layer of the six regular integral A2 Verma modules is semisimple. -/
theorem actualLayer_isSemisimple {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6) (n : ℕ) :
    IsSemisimpleModule (UniversalEnvelopingAlgebra ℂ Algebra)
      (ActualLayer cartan standardBase (orbitWeight lam i) n) := by
  obtain ⟨B,_,hnd,hB,_⟩ := exists_actualLayerForm cartan standardBase (orbitWeight lam i) n
  exact BGG.isSemisimple_of_contravariant_multiplicity cartan standardBase
    (actualLayer_isInCategoryO lam i n) (BGG.Chevalley.rootAntiInvolution cartan standardBase)
    (BGG.Chevalley.rootAntiInvolution_cartan cartan standardBase) B hB hnd
    (actualLayer_characterMultiplicity_le_one hlam i n)

/-- The actual layers are semisimple with exactly the six-row composition table. -/
theorem actualLayer_semisimple_table {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6) (n : ℕ) :
    IsSemisimpleModule (UniversalEnvelopingAlgebra ℂ Algebra)
      (ActualLayer cartan standardBase (orbitWeight lam i) n) ∧
    (∀ j, layerMultiplicity lam i n j =
      if (n=0 ∧ j=i) ∨ (0<n ∧ n+sixLength j=sixLength i) then 1 else 0) ∧
    (∀ ν, (∀ j : Fin 6, ν ≠ orbitWeight lam j) →
      BGG.characterMultiplicity cartan standardBase (actualLayer_isInCategoryO lam i n) ν = 0) :=
  ⟨actualLayer_isSemisimple hlam i n, fun j => layerMultiplicity_table hlam i j n,
    fun ν hν => actualLayer_characterMultiplicity_eq_zero_off_orbit hlam i n ν hν⟩
/-- Each actual layer is a finite direct sum of actual simple quotients at precisely permitted row labels. -/
theorem actualLayer_exists_simple_directSum {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6) (n : ℕ) :
    ∃ (k : ℕ) (label : Fin k → Fin 6),
      Nonempty ((ActualLayer cartan standardBase (orbitWeight lam i) n) ≃ₗ[UniversalEnvelopingAlgebra ℂ Algebra]
        (r : Fin k) → BGG.Verma.SimpleQuotient cartan standardBase (orbitWeight lam (label r))) ∧
      ∀ r, (n=0 ∧ label r=i) ∨ (0<n ∧ n+sixLength (label r)=sixLength i) := by
  classical
  let M := ActualLayer cartan standardBase (orbitWeight lam i) n
  let hO := actualLayer_isInCategoryO lam i n
  letI := actualLayer_isSemisimple hlam i n
  letI : Module.Finite (UniversalEnvelopingAlgebra ℂ Algebra) M := hO.1
  obtain ⟨k,S,e,hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp
    (UniversalEnvelopingAlgebra ℂ Algebra) M
  have hf (r : Fin k) : ∃ j : Fin 6,
      Nonempty ((S r) ≃ₗ[UniversalEnvelopingAlgebra ℂ Algebra]
        BGG.Verma.SimpleQuotient cartan standardBase (orbitWeight lam j)) ∧
      ((n=0 ∧ j=i) ∨ (0<n ∧ n+sixLength j=sixLength i)) := by
    letI := hS r
    obtain ⟨ν,⟨er⟩⟩ := (hO.submodule (S r)).exists_simpleQuotient_equiv cartan standardBase
    have he := congrArg (fun c => c ν)
      (BGG.ProjectiveMultiplicity.characterMultiplicity_equiv cartan standardBase
        (hO.submodule (S r)) (BGG.Verma.simpleQuotient_isInCategoryO cartan standardBase ν) er)
    rw [BGG.characterMultiplicity_simple] at he
    simp only [Finsupp.single_eq_same] at he
    have hm := BGG.characterMultiplicity_le_of_injective cartan standardBase (hO.submodule (S r)) hO
      (S r).subtype Subtype.val_injective ν
    rw [he] at hm
    have hex : ∃ j : Fin 6, ν=orbitWeight lam j := by
      by_contra hn
      push_neg at hn
      have hz := actualLayer_characterMultiplicity_eq_zero_off_orbit hlam i n ν hn
      change BGG.characterMultiplicity cartan standardBase hO ν=0 at hz
      omega
    obtain ⟨j,rfl⟩ := hex
    refine ⟨j,⟨er⟩,?_⟩
    change 1 ≤ layerMultiplicity lam i n j at hm
    rw [layerMultiplicity_table hlam] at hm
    split_ifs at hm with h
    · exact h
    · omega
  choose label elabel hlabel using hf
  exact ⟨k,label,⟨(e.trans DFinsupp.linearEquivFunOnFintype).trans (LinearEquiv.piCongrRight fun r => (elabel r).some)⟩,hlabel⟩
end BGG.Examples.Sl3




