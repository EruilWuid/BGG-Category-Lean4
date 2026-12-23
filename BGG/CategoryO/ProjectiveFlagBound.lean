import BGG.CategoryO.BGGReciprocity

/-! Actual projective presentations give upper bounds on Verma composition multiplicities. -/
noncomputable section
namespace BGG.Reciprocity
open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Any actual projective object surjecting onto a simple object also surjects onto its cover. -/
theorem projective_surjects_cover (T : CategoryO.{u,u,u} K L H (nPos H Δ)) [Projective T]
    (ν : H →ₗ[K] K) (q : T ⟶ NativeVermaExtensions.simpleObj H Δ ν)
    (hq : Function.Surjective q.hom) :
    ∃ a : T ⟶ ProjectiveClassification.P H Δ ν, Function.Surjective a.hom := by
  let C := ProjectiveClassification.simpleCover H Δ ν
  letI : Epi C.q := (categoryO_epi_iff_surjective H (nPos H Δ) C.q).mpr C.surjective
  obtain ⟨a,ha⟩ := Projective.factors q C.q
  exact ⟨a, C.essential.surjective_of_comp H Δ a (ha ▸ hq)⟩

/-- A flagged actual projective object mapping onto L(nu) bounds [M(mu):L(nu)] by its flag count. -/
theorem compositionMultiplicity_le_projective_flag
    (T : CategoryO.{u,u,u} K L H (nPos H Δ)) [Projective T]
    (F : VermaFiltration (M:=T.obj) H Δ) (ν μ : H →ₗ[K] K)
    (q : T ⟶ NativeVermaExtensions.simpleObj H Δ ν)
    (hq : Function.Surjective q.hom) :
    characterMultiplicity H Δ (NativeVermaExtensions.vermaObj H Δ μ).property ν ≤
      (F.multiplicity μ : ℤ) := by
  let τ := Chevalley.rootAntiInvolution H Δ
  have hτ := Chevalley.rootAntiInvolution_cartan H Δ
  let M := NativeVermaExtensions.vermaObj H Δ μ
  let D := HighestWeightDuality.dualVermaObj H Δ τ hτ μ
  obtain ⟨a,ha⟩ := projective_surjects_cover H Δ T ν q hq
  letI : Epi a := (categoryO_epi_iff_surjective H (nPos H Δ) a).mpr ha
  let pre : (ProjectiveClassification.P H Δ ν ⟶ D) →ₗ[K] (T ⟶ D) :=
    { toFun := fun f => a ≫ f
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp }
  have hinj : Function.Injective pre := by
    intro f g he
    exact (cancel_epi a).mp he
  letI := categoryO_hom_finite H Δ T D
  have hb := LinearMap.finrank_le_finrank_of_injective hinj
  have hf := StandardFiltration.finrank_hom_dualVerma_eq_multiplicity H Δ τ hτ T F μ
  have hp := ProjectiveMultiplicity.finrank_P_hom_eq_characterMultiplicity H Δ ν D
  have hc := CategoryODuality.characterMultiplicity_obj H Δ τ hτ M
  change Module.finrank K (ProjectiveClassification.P H Δ ν ⟶ D) ≤
    Module.finrank K (T ⟶ D) at hb
  rw [hf] at hb
  have hp' : (Module.finrank K (ProjectiveClassification.P H Δ ν ⟶ D) : ℤ) =
      characterMultiplicity H Δ M.property ν :=
    hp.trans (congrArg (fun c => c ν) hc)
  rw [← hp']
  exact_mod_cast hb

end BGG.Reciprocity
