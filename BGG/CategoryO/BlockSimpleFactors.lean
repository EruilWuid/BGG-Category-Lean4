import BGG.CategoryO.TranslationIntegralEquivalence

/-! Nonzero maps from exact images come from actual simple factors. -/
noncomputable section
namespace BGG.BlockSimpleFactors
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CategoryO
open scoped ModuleCat.Algebra

universe u v w
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K)
  {C : Type v} [Category.{w} C] [Abelian C]
  (F : CentralCategory H Δ (Center.centralCharacter H Δ lam) ⥤ C)
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
local notation "U" => UniversalEnvelopingAlgebra K L
open TranslationIntegralEquivalence
set_option maxHeartbeats 2400000

private def multiplicity (X : CentralCategory H Δ (Center.centralCharacter H Δ lam)) (μ : H →ₗ[K] K) : ℤ :=
  characterMultiplicity H Δ X.property.1 μ

private def subobject (X : CentralCategory H Δ (Center.centralCharacter H Δ lam))
    (Q : Submodule U X.obj) : CentralCategory H Δ (Center.centralCharacter H Δ lam) :=
  ⟨ModuleCat.of U Q, centralBlockProperty_submodule H Δ _ X.obj X.property Q⟩

private def quotientObject (X : CentralCategory H Δ (Center.centralCharacter H Δ lam))
    (Q : Submodule U X.obj) : CentralCategory H Δ (Center.centralCharacter H Δ lam) := by
  letI : Epi (ModuleCat.ofHom Q.mkQ) := (ModuleCat.epi_iff_surjective _).mpr Q.mkQ_surjective
  exact ⟨ModuleCat.of U (X.obj ⧸ Q), (centralCategoryProperty H Δ _).prop_of_epi
    (ModuleCat.ofHom Q.mkQ) X.property⟩

private theorem multiplicity_add (X : CentralCategory H Δ (Center.centralCharacter H Δ lam))
    (Q : Submodule U X.obj) (μ : H →ₗ[K] K) :
    multiplicity H Δ lam X μ =
      multiplicity H Δ lam (subobject H Δ lam X Q) μ +
        multiplicity H Δ lam (quotientObject H Δ lam X Q) μ := by
  exact congrArg (fun f => f μ)
    (characterMultiplicity_submodule_add_quotient H Δ X.property.1 Q)

private theorem multiplicity_nonnegative
    (X : CentralCategory H Δ (Center.centralCharacter H Δ lam)) (μ : H →ₗ[K] K) :
    0 ≤ multiplicity H Δ lam X μ :=
  characterMultiplicity_nonneg H Δ X.property.1 μ

private theorem multiplicity_of_orbit_iso
    (X : CentralCategory H Δ (Center.centralCharacter H Δ lam))
    (w : (rootSystem H).weylGroup) (e : X ≅ orbitSimple H Δ lam w) :
    multiplicity H Δ lam X (Center.dotAction H Δ w.val lam) = 1 := by
  let μ := Center.dotAction H Δ w.val lam
  let u := ((centralCategoryInclusion H Δ (Center.centralCharacter H Δ lam)).mapIso e).toLinearEquiv
  have he := ProjectiveMultiplicity.characterMultiplicity_equiv H Δ X.property.1
    (Verma.simpleQuotient_isInCategoryO H Δ μ) u
  change characterMultiplicity H Δ X.property.1 μ = 1
  rw [he, characterMultiplicity_simple, Finsupp.single_eq_same]

/-- A nonzero map from the exact image of a finite-length object detects an
actual composition factor whose image also has a nonzero map. -/
theorem exists_simple_factor
    (X : CentralCategory H Δ (Center.centralCharacter H Δ lam))
    (Y : C) (g : F.obj X ⟶ Y) (hg : g ≠ 0) :
    ∃ w : (rootSystem H).weylGroup,
      0 < characterMultiplicity H Δ X.property.1 (Center.dotAction H Δ w.val lam) ∧
        ∃ h : F.obj (orbitSimple H Δ lam w) ⟶ Y, h ≠ 0 := by
  classical
  let χ := Center.centralCharacter H Δ lam
  let P := centralCategoryProperty H Δ χ
  have aux : ∀ {M : Type u} [AddCommGroup M] [Module U M],
      IsFiniteLength U M → ∀ hM : P (ModuleCat.of U M),
      ∀ g : F.obj ⟨ModuleCat.of U M,hM⟩ ⟶ Y, g ≠ 0 →
      ∃ w : (rootSystem H).weylGroup,
        0 < multiplicity H Δ lam ⟨ModuleCat.of U M,hM⟩ (Center.dotAction H Δ w.val lam) ∧
          ∃ h : F.obj (orbitSimple H Δ lam w) ⟶ Y, h ≠ 0 := by
    intro M _ _ hM
    induction hM with
    | of_subsingleton =>
      intro h g hg
      let T : CentralCategory H Δ χ := ⟨ModuleCat.of U _,h⟩
      have hz : IsZero T := by
        apply (IsZero.iff_id_eq_zero _).mpr
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact Subsingleton.elim _ _
      exact (hg ((Functor.map_isZero F hz).eq_of_src _ _)).elim
    | @of_simple_quotient M _ _ Q hSimple _ ih =>
      intro hM g hg
      let B : CentralCategory H Δ χ := ⟨ModuleCat.of U M,hM⟩
      let A := subobject H Δ lam B Q
      let D := quotientObject H Δ lam B Q
      let j : A ⟶ B := ObjectProperty.homMk (ModuleCat.ofHom Q.subtype)
      let p : B ⟶ D := ObjectProperty.homMk (ModuleCat.ofHom Q.mkQ)
      have hsum (μ : H →ₗ[K] K) :
          multiplicity H Δ lam B μ = multiplicity H Δ lam A μ + multiplicity H Δ lam D μ :=
        multiplicity_add H Δ lam B Q μ
      by_cases h : F.map j ≫ g = 0
      · let S := ShortComplex.mk j p (by
          apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
          intro x
          exact (Submodule.Quotient.mk_eq_zero Q).mpr x.property)
        have he : S.ShortExact := by
          apply ShortExact.reflects_shortExact_of_faithful (centralCategoryInclusion H Δ χ)
          apply ModuleCat.shortComplex_shortExact
          · change Function.Exact Q.subtype Q.mkQ
            intro x
            exact ⟨fun hx => ⟨⟨x,(Submodule.Quotient.mk_eq_zero Q).mp hx⟩,rfl⟩,
              fun ⟨y,hy⟩ => (Submodule.Quotient.mk_eq_zero Q).mpr (hy ▸ y.property)⟩
          · exact Subtype.val_injective
          · exact Q.mkQ_surjective
        let c := CokernelCofork.ofπ g h
        let r := (he.map_of_exact F).gIsCokernel.desc c
        have hfac : F.map p ≫ r = g :=
          (he.map_of_exact F).gIsCokernel.fac c WalkingParallelPair.one
        have hr : r ≠ 0 := fun hz => hg (by simpa only [hz,comp_zero] using hfac.symm)
        obtain ⟨w,⟨e⟩⟩ := simple_is_orbit H Δ lam D hSimple
        let μ := Center.dotAction H Δ w.val lam
        have hm : multiplicity H Δ lam D μ = 1 := multiplicity_of_orbit_iso H Δ lam D w e
        have hpos : 0 < multiplicity H Δ lam B μ := by
          have hh := hsum μ
          have := multiplicity_nonnegative H Δ lam A μ
          omega
        refine ⟨w,hpos,F.map e.inv ≫ r,?_⟩
        intro hz
        exact hr ((cancel_epi (F.map e.inv)).mp (by simpa only [comp_zero] using hz))
      · obtain ⟨w,hw,g',hg'⟩ := ih A.property (F.map j ≫ g) h
        refine ⟨w,?_,g',hg'⟩
        let μ := Center.dotAction H Δ w.val lam
        change 0 < multiplicity H Δ lam A μ at hw
        change 0 < multiplicity H Δ lam B μ
        rw [hsum]
        exact add_pos_of_pos_of_nonneg hw (multiplicity_nonnegative H Δ lam D μ)
  rcases X with ⟨M,hM⟩
  exact aux ((show IsInCategoryO K L H (nPos H Δ) M from hM.1).isFiniteLength H Δ) hM g hg

end BGG.BlockSimpleFactors
