import BGG.CategoryO.ProjectiveVerma

noncomputable section
namespace BGG.CategoryO
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Every weight of a central block lies below a highest weight with that same
central character. The proof uses the simple head of the cyclic module it generates. -/
theorem centralBlock_weight_le_highest
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (M : ModuleCat.{max u v} (UniversalEnvelopingAlgebra K L))
    (hM : centralBlockProperty H Δ χ M) (μ : H →ₗ[K] K) (v : M) (hv : v ≠ 0)
    (hw : ∀ h : H, UniversalEnvelopingAlgebra.ι K (h:L) • v = μ h • v) :
    ∃ ν : H →ₗ[K] K, Center.centralCharacter H Δ ν = χ ∧
      WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) μ ν := by
  let A := UniversalEnvelopingAlgebra K L
  let C : Submodule A M := Submodule.span A {v}
  let c : C := ⟨v, Submodule.subset_span rfl⟩
  have hc : c ≠ 0 := fun h => hv (congrArg Subtype.val h)
  let : Nontrivial C := ⟨⟨c,0,hc⟩⟩
  let : IsNoetherianRing A := enveloping_isNoetherianRing
  have hC := centralBlockProperty_submodule H Δ χ M hM C
  have hCO : IsInCategoryO K L H (nPos H Δ) C := hC.1
  let : Module.Finite A C := hCO.1
  obtain ⟨J,hJ⟩ := IsCoatomic.exists_coatom (α := Submodule A C)
  let : IsSimpleModule A (C ⧸ J) := isSimpleModule_iff_isCoatom.mpr hJ
  let : Nontrivial (C ⧸ J) := IsSimpleModule.nontrivial A (C ⧸ J)
  have hcJ : J.mkQ c ≠ 0 := by
    intro hz
    have hcj := (Submodule.Quotient.mk_eq_zero J).mp hz
    apply hJ.ne_top
    apply top_unique
    intro x hx
    have hle : C ≤ J.map C.subtype := by
      apply Submodule.span_le.mpr
      intro y hy
      have hyv : y = v := hy
      subst y
      exact ⟨c,hcj,rfl⟩
    obtain ⟨y,hy,hxy⟩ := hle x.property
    have he : y = x := Subtype.ext hxy
    exact he ▸ hy
  have hQ := centralBlockProperty_quotient H Δ χ _ hC J
  have hQO : IsInCategoryO K L H (nPos H Δ) (C ⧸ J) := hQ.1
  obtain ⟨ν,⟨e⟩⟩ := hQO.exists_simpleQuotient_equiv H Δ
  refine ⟨ν, scalar_character_eq_of_generalized _ _ hQ.2
    (Center.central_smul_of_simpleQuotient_equiv H Δ ν e), ?_⟩
  let f := e.symm.toLinearMap.comp (Verma.maximalSubmodule H Δ ν).mkQ
  apply Verma.weight_le_highest_of_surjective H Δ ν f
    (e.symm.surjective.comp (Verma.maximalSubmodule H Δ ν).mkQ_surjective) (v:=J.mkQ c) ?_ hcJ
  intro h
  rw [← map_smul]
  have hcweight : UniversalEnvelopingAlgebra.ι K (h:L) • c = μ h • c := Subtype.ext (hw h)
  rw [hcweight]
  exact (J.mkQ.restrictScalars K).map_smul _ _
end BGG.CategoryO

namespace BGG.CategoryO
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Humphreys 3.8: a Verma module at a maximal element of its Weyl dot orbit
is projective in its actual generalized central-character block. Integrality
and algebraic closure are not assumptions. -/
theorem verma_projective_of_dot_maximal (lam : H →ₗ[K] K)
    (hmax : ∀ g : (rootSystem H).weylGroup,
      WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) lam
        (Center.dotAction H Δ g lam) → Center.dotAction H Δ g lam = lam) :
    Projective (⟨ModuleCat.of (UniversalEnvelopingAlgebra K L) (Verma.Space H Δ lam),
      verma_centralBlockProperty H Δ lam⟩ :
      ObjectProperty.FullSubcategory (centralBlockProperty H Δ (Center.centralCharacter H Δ lam))) := by
  apply verma_projective_of_no_higher_weights H Δ
    (centralBlockProperty H Δ (Center.centralCharacter H Δ lam)) (fun _ h => h.1)
    (centralBlockProperty_quotient H Δ _) lam (verma_centralBlockProperty H Δ lam)
  intro M hM i v hw
  by_contra hv
  obtain ⟨ν,hν,hle⟩ := centralBlock_weight_le_highest H Δ _ M hM
    (lam + (generatorBasis H Δ).baseSupp i) v hv hw
  obtain ⟨g,hg⟩ := Center.weylDotOrbit_of_centralCharacter_eq H Δ
    (Center.harishChandraInvariantHom_surjective H Δ) ν lam hν
  rw [generatorBasis_baseSupp] at hle
  have hstep := weightLE_add_simpleRoot (k:=K)
    (fun j : Δ.support => (rootSystem H).root j) lam i
  have he : ν = lam := by
    apply hg.symm.trans
    apply hmax g
    rw [hg]
    exact weightLE_trans hstep hle
  rw [he] at hle
  have habs := weightLE_antisymm Δ.linearIndepOn_root hstep hle
  have hz : (rootSystem H).root i = 0 :=
    add_left_cancel (habs.symm.trans (add_zero lam).symm)
  have hLI : LinearIndependent K (fun j : Δ.support => (rootSystem H).root j) :=
    Δ.linearIndepOn_root
  exact hLI.ne_zero i hz
end BGG.CategoryO



