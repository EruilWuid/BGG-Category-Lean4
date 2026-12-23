import BGG.Examples.Sl3.JantzenSemisimple
import BGG.CategoryO.LoewyNaturality
import BGG.CategoryO.MultiplicityZero
import BGG.Verma.RootWallGramKernel

/-! The Jantzen filtration is exactly the actual Loewy radical series in the regular A2 blocks. -/

noncomputable section

namespace BGG.Examples.Sl3

open LieAlgebra.IsKilling BGG.Weight BGG.Jantzen.Deformation BGG.LoewyRadicalSeries
open scoped Classical

local notation "U" => UniversalEnvelopingAlgebra ℂ Algebra
local notation "V[" lam "," i "]" => BGG.Verma.Space cartan standardBase (orbitWeight lam i)
local notation "F[" lam "," i "," n "]" => reducedFiltration cartan standardBase (orbitWeight lam i) n
local notation "R[" lam "," i "," n "]" => series U (BGG.Verma.Space cartan standardBase (orbitWeight lam i)) n

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

local instance loewyNoetherian : IsNoetherianRing U := BGG.enveloping_isNoetherianRing

/-- The canonical Verma radical is the sole maximal submodule. -/
theorem jacobson_eq_verma_maximal (ν : cartan →ₗ[ℂ] ℂ) :
    Module.jacobson U (BGG.Verma.Space cartan standardBase ν) =
      BGG.Verma.maximalSubmodule cartan standardBase ν := by
  let Q := BGG.Verma.maximalSubmodule cartan standardBase ν
  have hQ : IsCoatom Q := BGG.Verma.maximalSubmodule_isCoatom cartan standardBase ν
  apply le_antisymm
  · exact sInf_le hQ
  · apply le_sInf
    intro T hT
    have hle := BGG.Verma.proper_le_maximalSubmodule cartan standardBase ν T hT.ne_top
    exact le_of_eq ((hT.le_iff_eq hQ.ne_top).mp hle)

/-- There is a label one length step above any lower label and still below the chosen upper label. -/
theorem exists_next_label (i j : Fin 6) (h : sixLength j < sixLength i) :
    ∃ k : Fin 6, sixLength k = sixLength j+1 ∧ (k=i ∨ sixLength k < sixLength i) := by
  exact (by decide : ∀ i j : Fin 6, sixLength j < sixLength i →
    ∃ k : Fin 6, sixLength k = sixLength j+1 ∧ (k=i ∨ sixLength k < sixLength i)) i j h

/-- Every genuine Verma embedding at length difference at least n can be realized inside the
nth actual radical submodule, by composing embeddings through the adjacent length labels. -/
theorem embeds_into_loewy_term {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam)
    (i j : Fin 6) (n : ℕ) (hij : j=i ∨ sixLength j < sixLength i) (h : n+sixLength j ≤ sixLength i) :
    ∃ f : V[lam,j] →ₗ[U] R[lam,i,n], Function.Injective f := by
  have hl (k : Fin 6) := (BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam k)).isFiniteLength
    cartan standardBase
  letI : IsArtinian U V[lam,i] := (isFiniteLength_iff_isNoetherian_isArtinian.mp (hl i)).2
  induction n generalizing j with
  | zero =>
    obtain ⟨f,hf⟩ := (embedding_table hlam j i).mpr hij
    let g : V[lam,j] →ₗ[U] R[lam,i,0] := f.codRestrict _ (fun _ => Submodule.mem_top)
    exact ⟨g,fun x y he => hf (congrArg Subtype.val he)⟩
  | succ n ih =>
    obtain ⟨k,hjk,hki⟩ := exists_next_label i j (by omega)
    have hkn : n+sixLength k ≤ sixLength i := by omega
    obtain ⟨g,hg⟩ := ih k hki hkn
    obtain ⟨f,hf⟩ := (embedding_table hlam j k).mpr (Or.inr (by omega))
    have hne : orbitWeight lam j ≠ orbitWeight lam k := by
      intro he
      have hjk' := (orbitWeight_injective hlam) he
      subst k
      omega
    have hF : f.range ≤ BGG.Verma.maximalSubmodule cartan standardBase (orbitWeight lam k) :=
      BGG.Verma.hom_range_le_maximal_of_ne cartan standardBase f hf hne
    have hrad := jacobson_map_le g
    let p := (R[lam,i,n]).subtype.comp (g.comp f)
    let e : V[lam,j] →ₗ[U] R[lam,i,n+1] := p.codRestrict _ (fun v => by
      have hv := hF (LinearMap.mem_range_self f v)
      rw [← jacobson_eq_verma_maximal] at hv
      change p v ∈ (Module.jacobson U R[lam,i,n]).map (R[lam,i,n]).subtype
      exact ⟨g (f v),hrad ⟨f v,hv,rfl⟩,rfl⟩)
    refine ⟨e,?_⟩
    intro x y he
    exact hf (hg ((R[lam,i,n]).subtype_injective
      (congrArg (fun v : R[lam,i,n+1] => v.val) he)))

/-- Humphreys 8.14 in regular integral type A2: the actual Jantzen filtration is the Loewy radical series. -/
theorem jantzen_eq_loewy {lam : cartan →ₗ[ℂ] ℂ}
    (hlam : RegularAntidominantIntegral cartan standardBase lam) (i : Fin 6) (n : ℕ) :
    F[lam,i,n] = R[lam,i,n] := by
  by_cases hn : n=0
  · subst n
    exact reducedFiltration_zero cartan standardBase (orbitWeight lam i)
  let M := V[lam,i]
  let hM := BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam i)
  letI : IsArtinian U M := (isFiniteLength_iff_isNoetherian_isArtinian.mp (hM.isFiniteLength cartan standardBase)).2
  let A := F[lam,i,n]
  let B := R[lam,i,n]
  have hBA : B ≤ A := series_le_of_semisimple_layers (fun j => F[lam,i,j])
    (reducedFiltration_zero cartan standardBase (orbitWeight lam i)) (actualLayer_isSemisimple hlam i) n
  let Q := B.comap A.subtype
  let hA := hM.submodule A
  let hQ := hA.quotient Q
  have hzero (ν : cartan →ₗ[ℂ] ℂ) :
      BGG.characterMultiplicity cartan standardBase hQ ν = 0 := by
    have h0 := BGG.characterMultiplicity_nonneg cartan standardBase hQ ν
    by_contra hnz
    have hp : 0 < BGG.characterMultiplicity cartan standardBase hQ ν := by omega
    have ha := congrArg (fun c => c ν) (BGG.characterMultiplicity_submodule_add_quotient cartan standardBase hA Q)
    simp only [Finsupp.add_apply] at ha
    have hs := BGG.characterMultiplicity_nonneg cartan standardBase (hA.submodule Q) ν
    have hAm := BGG.characterMultiplicity_le_of_injective cartan standardBase hA hM
      A.subtype A.subtype_injective ν
    obtain ⟨j,rfl⟩ : ∃ j : Fin 6, orbitWeight lam j = ν := by
      by_contra hf
      have hnot (k : Fin 6) : ν ≠ orbitWeight lam k := fun hk => hf ⟨k,hk.symm⟩
      rw [verma_characterMultiplicity_eq_zero_off_orbit hlam i ν hnot] at hAm
      omega
    have htable : BGG.characterMultiplicity cartan standardBase hA (orbitWeight lam j) =
        (if n+sixLength j ≤ sixLength i then 1 else 0) :=
      jantzenMultiplicity_table hlam i j n (Nat.pos_of_ne_zero hn)
    by_cases hlen : n+sixLength j ≤ sixLength i
    · rw [if_pos hlen] at htable
      obtain ⟨f,hf⟩ := embeds_into_loewy_term hlam i j n (Or.inr (by omega)) hlen
      let g := (Submodule.inclusion hBA).comp f
      let q : V[lam,j] →ₗ[U] Q := g.codRestrict _ (fun z => (f z).property)
      have hq : Function.Injective q := fun x y he =>
        hf ((Submodule.inclusion_injective hBA) (congrArg Subtype.val he))
      have hle := BGG.characterMultiplicity_le_of_injective cartan standardBase
        (BGG.Verma.isInCategoryO cartan standardBase (orbitWeight lam j)) (hA.submodule Q)
        q hq (orbitWeight lam j)
      rw [BGG.Verma.characterMultiplicity_highest] at hle
      omega
    · rw [if_neg hlen] at htable
      omega
  have hs : Subsingleton (A ⧸ Q) := hQ.subsingleton_of_characterMultiplicity_zero cartan standardBase hzero
  have ht : Q = ⊤ := Submodule.Quotient.subsingleton_iff.mp hs
  apply le_antisymm _ hBA
  intro v hv
  have hq : (⟨v,hv⟩ : A) ∈ Q := by rw [ht]; trivial
  exact hq

end BGG.Examples.Sl3

