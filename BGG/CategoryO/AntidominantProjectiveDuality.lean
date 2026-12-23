import BGG.CategoryO.AntidominantTensorInjective
import BGG.CategoryO.ProjectiveAntidominantSocle
import BGG.CategoryO.Idempotents
import BGG.Verma.AntidominantIntegralFlag

/-! An injective antidominant projective cover is self-dual. -/
noncomputable section
namespace BGG.AntidominantProjectiveDuality
open CategoryTheory BGG.CategoryO LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
set_option maxHeartbeats 3000000

/-- A split injection from a nonzero domain into an indecomposable module gives an equivalence. -/
private theorem bijective_of_split_into_indecomposable {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Nontrivial N]
    (hM : ModuleIndecomposable R M) (i : N →ₗ[R] M) (p : M →ₗ[R] N)
    (he : ∀ x, p (i x) = x) : Function.Bijective i := by
  refine ⟨Function.LeftInverse.injective he,?_⟩
  let f := i.comp p
  have hf : IsIdempotentElem f := by
    show f * f = f
    ext x
    change i (p (i (p x))) = i (p x)
    rw [he]
  rcases hM.idempotent_eq_zero_or_one f hf with hz | ho
  · obtain ⟨x,hx⟩ := exists_ne (0 : N)
    have hfix : f (i x) = i x := by change i (p (i x)) = i x; rw [he]
    rw [hz,LinearMap.zero_apply] at hfix
    exact (hx ((he x).symm.trans (by rw [← hfix,map_zero]))).elim
  · intro x
    exact ⟨p x,DFunLike.congr_fun ho x⟩

/-- An injective antidominant projective cover is its own restricted dual. -/
theorem self_dual_of_injective (lam : H →ₗ[K] K)
    (ha : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0 < n →
      (lam + Center.rho H Δ) ((rootSystem H).coroot a) ≠ (n : K))
    (hI : Injective (ProjectiveClassification.P H Δ lam)) :
    Nonempty ((CategoryODuality.chevalleyEquivalence H Δ).functor.obj
      (Opposite.op (ProjectiveClassification.P H Δ lam)) ≅ ProjectiveClassification.P H Δ lam) := by
  let P := ProjectiveClassification.P H Δ lam
  let C := ProjectiveClassification.simpleCover H Δ lam
  let S := NativeVermaExtensions.simpleObj H Δ lam
  let E := CategoryODuality.chevalleyEquivalence H Δ
  let D := E.functor
  letI : D.IsEquivalence := E.isEquivalence_functor
  let Q := D.obj (Opposite.op P)
  letI : Injective P := hI
  letI : Projective Q := (E.map_projective_iff _).mpr inferInstance
  letI : Epi C.q := (categoryO_epi_iff_surjective H (nPos H Δ) C.q).mpr C.surjective
  let τ := Chevalley.rootAntiInvolution H Δ
  let hτ := Chevalley.rootAntiInvolution_cartan H Δ
  let eS : D.obj (Opposite.op S) ≅ S := StandardFiltrationCriterion.simpleDualIso H Δ τ hτ lam
  letI : Mono C.q.op := CategoryTheory.op_mono_of_epi C.q
  have hmap : Mono (D.map C.q.op) := D.map_mono _
  let intoQ : S ⟶ Q := eS.inv ≫ D.map C.q.op
  letI : IsSimpleModule U S.obj := Verma.simpleQuotient_isSimple H Δ lam
  letI : Nontrivial S.obj := IsSimpleModule.nontrivial U S.obj
  have hinto : Function.Injective intoQ.hom :=
    ((categoryO_mono_iff_injective H (nPos H Δ) (D.map C.q.op)).mp hmap).comp
      ((categoryO_mono_iff_injective H (nPos H Δ) eS.inv).mp inferInstance)
  letI : Nontrivial Q.obj := hinto.nontrivial
  have hQ : IsInCategoryO K L H (nPos H Δ) Q.obj := Q.property
  obtain ⟨ν,⟨b,hb⟩,_⟩ := StandardFiltrationCriterion.exists_minimal_simple_head H Δ hQ
  let T := NativeVermaExtensions.simpleObj H Δ ν
  let q : Q ⟶ T := ObjectProperty.homMk (ConcreteCategory.ofHom (C := ModuleCat U) (X := Q.obj) (Y := T.obj) b)
  letI : Epi q := (categoryO_epi_iff_surjective H (nPos H Δ) q).mpr hb
  let eT : D.obj (Opposite.op T) ≅ T := StandardFiltrationCriterion.simpleDualIso H Δ τ hτ ν
  let d : P ≅ D.obj (Opposite.op Q) := CategoryODuality.evalIso H Δ τ hτ P
  let intoP : T ⟶ P := eT.inv ≫ D.map q.op ≫ d.inv
  letI : Mono intoP := by dsimp only [intoP]; infer_instance
  have hν : ν = lam := by
    letI : IsSimpleModule U T.obj := Verma.simpleQuotient_isSimple H Δ ν
    let i := intoP.hom.hom
    let e := LinearEquiv.ofInjective i ((categoryO_mono_iff_injective H (nPos H Δ) intoP).mp inferInstance)
    have hi : IsAtom i.range := isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr e.symm)
    obtain ⟨e'⟩ := ProjectiveAntidominantSocle.simple_submodule_equiv H Δ lam lam ha rfl rfl _ hi
    exact (Verma.simpleQuotient_equiv_iff H Δ ν lam).mp ⟨e.trans e'⟩
  subst ν
  have hq : Function.Surjective q.hom := hb
  obtain ⟨a,ha'⟩ := Reciprocity.projective_surjects_cover H Δ Q lam q hq
  letI : Epi a := (categoryO_epi_iff_surjective H (nPos H Δ) a).mpr ha'
  letI : Projective P := ProjectiveClassification.P_projective H Δ lam
  obtain ⟨s,hs⟩ := Projective.factors (𝟙 P) a
  let i : Q ⟶ P := D.map a.op ≫ d.inv
  let r : P ⟶ Q := d.hom ≫ D.map s.op
  have hret : i ≫ r = 𝟙 Q := by
    calc
      i ≫ r = D.map a.op ≫ D.map s.op := by simp [i,r,Category.assoc]
      _ = D.map (a.op ≫ s.op) := (D.map_comp _ _).symm
      _ = D.map (𝟙 (Opposite.op P)) := by rw [← CategoryTheory.op_comp, hs, CategoryTheory.op_id]
      _ = 𝟙 Q := D.map_id _
  have hi : ∀ x : Q.obj, r.hom.hom (i.hom.hom x) = x :=
    fun x => congrArg (fun f : Q ⟶ Q => f.hom.hom x) hret
  have hind := ProjectiveClassification.P_indecomposable H Δ lam
  exact ⟨ObjectProperty.isoMk _ (LinearEquiv.ofBijective i.hom.hom
    (bijective_of_split_into_indecomposable hind i.hom.hom r.hom.hom hi)).toModuleIso⟩

/-- Humphreys 4.10: the projective cover at any integral antidominant weight is self-dual. -/
theorem self_dual_of_integral_antidominant (lam : H →ₗ[K] K)
    (hint : Center.IntegralWeight H Δ lam)
    (ha : ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0 < n →
      (lam + Center.rho H Δ) ((rootSystem H).coroot a) ≠ (n : K)) :
    Nonempty ((CategoryODuality.chevalleyEquivalence H Δ).functor.obj
      (Opposite.op (ProjectiveClassification.P H Δ lam)) ≅ ProjectiveClassification.P H Δ lam) := by
  let ν := -lam - Center.rho H Δ
  have hν : DominantIntegral H Δ ν := Verma.antidominant_tensor_weight_dominant H Δ lam hint ha
  have he : -Center.rho H Δ - ν = lam := by dsimp [ν]; abel
  have hI := AntidominantTensorInjective.cover_injective H Δ ν hν
  rw [he] at hI
  exact self_dual_of_injective H Δ lam ha hI

end BGG.AntidominantProjectiveDuality
