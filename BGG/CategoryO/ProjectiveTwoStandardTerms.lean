import BGG.CategoryO.ProjectiveCoverSplit
import BGG.CategoryO.StandardFiltrationHomMultiplicity
import BGG.CategoryO.StandardFiltrationCriterionExt
import BGG.CategoryO.ProjectiveFlags
import BGG.CategoryO.HighestWeightDuality

/-! Identifying an actual projective with a projective cover from two standard terms. -/

noncomputable section

namespace BGG.ProjectiveClassification

open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
private abbrev CoverCategory := CategoryO.{u,u,u} K L H (nPos H Δ)
local notation "O" => CoverCategory H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000

/-- A genuine finite-length nonzero object admits a nonzero map onto an actual simple. -/
theorem exists_nonzero_simple_quotient (X : O) [Nontrivial X.obj] :
    ∃ (μ : Wt) (f : X ⟶ NativeVermaExtensions.simpleObj H Δ μ), f ≠ 0 := by
  letI := (isFiniteLength_iff_isNoetherian_isArtinian.mp (X.property.isFiniteLength H Δ)).1
  letI : IsCoatomic (Submodule U X.obj) := inferInstance
  obtain ⟨Q,hQ⟩ := IsCoatomic.exists_coatom (α := Submodule U X.obj)
  letI : IsSimpleModule U (X.obj ⧸ Q) := isSimpleModule_iff_isCoatom.mpr hQ
  obtain ⟨μ,⟨e⟩⟩ := (X.property.quotient Q).exists_simpleQuotient_equiv H Δ
  let f : X ⟶ NativeVermaExtensions.simpleObj H Δ μ :=
    ObjectProperty.homMk (ModuleCat.ofHom (e.toLinearMap.comp Q.mkQ))
  have hs : Function.Surjective f.hom.hom := e.surjective.comp Q.mkQ_surjective
  refine ⟨μ,f,fun h => ?_⟩
  obtain ⟨x,hx⟩ := hs (Verma.simpleGenerator H Δ μ)
  rw [h] at hx
  exact Verma.simpleGenerator_ne_zero H Δ μ hx.symm

/-- A nonzero simple quotient of a Verma-filtered object detects a positive standard coefficient. -/
theorem vermaMultiplicity_pos_of_simple_quotient (X : O) (μ : Wt)
    (F : VermaFiltration (M := X.obj) H Δ)
    (f : X ⟶ NativeVermaExtensions.simpleObj H Δ μ) (hf : f ≠ 0) :
    0 < vermaMultiplicity H Δ X.property μ := by
  let τ := Chevalley.rootAntiInvolution H Δ
  let hτ := Chevalley.rootAntiInvolution_cartan H Δ
  let V := NativeVermaExtensions.vermaObj H Δ μ
  let S := NativeVermaExtensions.simpleObj H Δ μ
  let q : V ⟶ S := ObjectProperty.homMk (ModuleCat.ofHom (Verma.maximalSubmodule H Δ μ).mkQ)
  letI : Epi q := (categoryO_epi_iff_surjective H (nPos H Δ) q).mpr (Verma.maximalSubmodule H Δ μ).mkQ_surjective
  letI : Mono q.op := CategoryTheory.op_mono_of_epi q
  let E := CategoryODuality.chevalleyEquivalence H Δ
  let j : S ⟶ HighestWeightDuality.dualVermaObj H Δ τ hτ μ :=
    (StandardFiltrationCriterion.simpleDualIso H Δ τ hτ μ).inv ≫ E.functor.map q.op
  letI : Mono j := by dsimp only [j]; infer_instance
  let g := f ≫ j
  have hg : g ≠ 0 := by
    intro he
    apply hf
    apply (cancel_mono j).mp
    simpa [g] using he
  letI := categoryO_hom_finite H Δ X (HighestWeightDuality.dualVermaObj H Δ τ hτ μ)
  have hd : 0 < finrank K (X ⟶ HighestWeightDuality.dualVermaObj H Δ τ hτ μ) := by
    have : Nontrivial (X ⟶ HighestWeightDuality.dualVermaObj H Δ τ hτ μ) :=
      ⟨⟨g,0,hg⟩⟩
    exact finrank_pos
  rw [StandardFiltration.finrank_hom_dualVerma_eq_multiplicity H Δ τ hτ X F μ] at hd
  rw [F.vermaMultiplicity_eq_vector H Δ X.property,F.multiplicityVector_apply]
  exact_mod_cast hd

/-- Zero actual Verma character coefficients force the underlying object to be zero. -/
theorem subsingleton_of_vermaMultiplicity_eq_zero (X : O)
    (h : vermaMultiplicity H Δ X.property = 0) : Subsingleton X.obj := by
  let x : characterLattice H Δ := ⟨formalCharacter H X.obj,
    X.property.formalCharacter_mem_characterLattice H Δ⟩
  have hx : x = 0 := (vermaCharacterBasis H Δ).repr.injective
    (h.trans (map_zero (vermaCharacterBasis H Δ).repr).symm)
  exact (X.property.formalCharacter_eq_zero_iff H Δ).mp (congrArg Subtype.val hx)

/-- A projective object with only zero standard coefficients in a projective
splitting is the zero complement. -/
private def splitZeroComplement (X Y Z : O) (h : vermaMultiplicity H Δ Z.property = 0)
    (e : X.obj ≃ₗ[U] Y.obj × Z.obj) : X.obj ≃ₗ[U] Y.obj := by
  letI := subsingleton_of_vermaMultiplicity_eq_zero H Δ Z h
  let a := LinearMap.fst U Y.obj Z.obj
  let b : Y.obj →ₗ[U] Y.obj × Z.obj := LinearMap.prod LinearMap.id 0
  have h₁ : a.comp b = LinearMap.id := rfl
  have h₂ : b.comp a = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Prod.ext rfl (Subsingleton.elim _ _)
  let e' : (Y.obj × Z.obj) ≃ₗ[U] Y.obj := LinearEquiv.ofLinear a b h₁ h₂
  exact e.trans e'

/-- If the desired cover has two specified standard terms and the other possible
head has just one, those two terms uniquely determine the actual projective module. -/
theorem projective_equiv_of_two_standard_terms (X : O) [Projective X] (μ ν : Wt) (hne : μ≠ν)
    (hμ : vermaMultiplicity H Δ (P H Δ μ).property = Finsupp.single μ 1)
    (hν : vermaMultiplicity H Δ (P H Δ ν).property = Finsupp.single μ 1 + Finsupp.single ν 1)
    (hX : vermaMultiplicity H Δ X.property = Finsupp.single μ 1 + Finsupp.single ν 1) :
    Nonempty (X.obj ≃ₗ[U] (P H Δ ν).obj) := by
  letI : Nontrivial X.obj := by
    apply not_subsingleton_iff_nontrivial.mp
    intro hz
    have h0 := congrArg (fun c => c μ) hX
    unfold vermaMultiplicity at h0
    have hz' := (X.property.formalCharacter_eq_zero_iff H Δ).mpr hz
    have hc : (⟨formalCharacter H X.obj,X.property.formalCharacter_mem_characterLattice H Δ⟩ : characterLattice H Δ) = 0 :=
      Subtype.ext hz'
    rw [hc,map_zero] at h0
    simp [hne,Ne.symm hne] at h0
  obtain ⟨a,q,hq⟩ := exists_nonzero_simple_quotient H Δ X
  obtain ⟨F⟩ := CategoryO.projective_has_vermaFiltration H Δ X
  have ha := vermaMultiplicity_pos_of_simple_quotient H Δ X a F q hq
  have hs : a=μ ∨ a=ν := by
    by_contra! hs
    rw [hX,Finsupp.add_apply,Finsupp.single_eq_of_ne hs.1,Finsupp.single_eq_of_ne hs.2,zero_add] at ha
    omega
  rcases hs with h | h
  · subst a
    obtain ⟨Y,hY,⟨_⟩,he⟩ := split_cover_of_simple_quotient H Δ X μ q hq
    letI := hY
    have hy : vermaMultiplicity H Δ Y.property = Finsupp.single ν 1 :=
      add_left_cancel ((he.symm.trans hX).trans (congrArg (· + Finsupp.single ν 1) hμ.symm))
    have hchar : formalCharacter H Y.obj ≠ 0 := by
      intro h
      have h0 := congrArg (fun c => c ν) hy
      unfold vermaMultiplicity at h0
      have hz : (⟨formalCharacter H Y.obj,Y.property.formalCharacter_mem_characterLattice H Δ⟩ : characterLattice H Δ) = 0 :=
        Subtype.ext h
      rw [hz,map_zero,Finsupp.zero_apply,Finsupp.single_eq_same] at h0
      omega
    letI : Nontrivial Y.obj := not_subsingleton_iff_nontrivial.mp
      (fun h => hchar ((Y.property.formalCharacter_eq_zero_iff H Δ).mpr h))
    obtain ⟨b,p,hp⟩ := exists_nonzero_simple_quotient H Δ Y
    obtain ⟨G⟩ := CategoryO.projective_has_vermaFiltration H Δ Y
    have hb := vermaMultiplicity_pos_of_simple_quotient H Δ Y b G p hp
    have hb' : b = ν := by
      by_contra h
      rw [hy,Finsupp.single_eq_of_ne h] at hb
      omega
    subst b
    obtain ⟨Z,hZ,⟨_⟩,hz⟩ := split_cover_of_simple_quotient H Δ Y ν p hp
    letI := hZ
    obtain ⟨J⟩ := CategoryO.projective_has_vermaFiltration H Δ Z
    have hpos := J.vermaMultiplicity_nonneg H Δ Z.property μ
    have hcontr := congrArg (fun c => c μ) (hy.symm.trans hz)
    rw [hν,Finsupp.add_apply,Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hne] at hcontr
    omega
  · subst a
    obtain ⟨Y,_,⟨e⟩,he⟩ := split_cover_of_simple_quotient H Δ X ν q hq
    have h' : vermaMultiplicity H Δ (P H Δ ν).property+vermaMultiplicity H Δ Y.property =
        vermaMultiplicity H Δ (P H Δ ν).property+0 :=
      he.symm.trans ((hX.trans hν.symm).trans (add_zero _).symm)
    have hz := add_left_cancel h'
    exact ⟨splitZeroComplement H Δ X (P H Δ ν) Y hz e⟩

end BGG.ProjectiveClassification