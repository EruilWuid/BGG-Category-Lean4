import BGG.CategoryO.AntidominantProjectiveDuality
import BGG.CategoryO.ExtOneBlockLinkage

/-! A self-dual projective cover has the antidominant highest weight of its joint block. -/

noncomputable section

namespace BGG.ProjectiveSelfDualConverse

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO
open scoped ModuleCat.Algebra

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- A self-dual projective cover has an antidominant label, at arbitrary weights. -/
theorem antidominant_of_self_dual (μ : H →ₗ[K] K)
    (hdual : Nonempty ((CategoryODuality.chevalleyEquivalence H Δ).functor.obj
      (Opposite.op (ProjectiveClassification.P H Δ μ)) ≅ ProjectiveClassification.P H Δ μ)) :
    ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0 < n →
      (μ + Center.rho H Δ) ((rootSystem H).coroot a) ≠ (n : K) := by
  obtain ⟨lam, ⟨hlink, ha⟩, _⟩ := ExtOneBlockLinkage.existsUnique_antidominant H Δ μ
  obtain ⟨hχ, hcoset⟩ := (ExtOneBlockLinkage.linked_iff_central_and_coset H Δ lam μ).mp hlink
  obtain ⟨eP⟩ := hdual
  let P := ProjectiveClassification.P H Δ μ
  let C := ProjectiveClassification.simpleCover H Δ μ
  let S := NativeVermaExtensions.simpleObj H Δ μ
  let E := CategoryODuality.chevalleyEquivalence H Δ
  let D := E.functor
  letI : D.IsEquivalence := E.isEquivalence_functor
  letI : Epi C.q := (categoryO_epi_iff_surjective H (nPos H Δ) C.q).mpr C.surjective
  letI : Mono C.q.op := CategoryTheory.op_mono_of_epi C.q
  letI : Mono (D.map C.q.op) := D.map_mono _
  let eS : D.obj (Opposite.op S) ≅ S :=
    StandardFiltrationCriterion.simpleDualIso H Δ (Chevalley.rootAntiInvolution H Δ)
      (Chevalley.rootAntiInvolution_cartan H Δ) μ
  let i : S ⟶ P := eS.inv ≫ D.map C.q.op ≫ eP.hom
  have hi : Mono i := by dsimp only [i]; infer_instance
  let j := i.hom.hom
  let e := LinearEquiv.ofInjective j ((categoryO_mono_iff_injective H (nPos H Δ) i).mp hi)
  letI : IsSimpleModule U S.obj := Verma.simpleQuotient_isSimple H Δ μ
  have hatom : IsAtom j.range := isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr e.symm)
  obtain ⟨e'⟩ := ProjectiveAntidominantSocle.simple_submodule_equiv H Δ lam μ ha hχ.symm hcoset.symm
    j.range hatom
  have hm : μ = lam := (Verma.simpleQuotient_equiv_iff H Δ μ lam).mp ⟨e.trans e'⟩
  rw [hm]
  exact ha

/-- For integral labels the projective cover is self-dual exactly at the antidominant label. -/
theorem integral_self_dual_iff (μ : H →ₗ[K] K) (hμ : Center.IntegralWeight H Δ μ) :
    Nonempty ((CategoryODuality.chevalleyEquivalence H Δ).functor.obj
      (Opposite.op (ProjectiveClassification.P H Δ μ)) ≅ ProjectiveClassification.P H Δ μ) ↔
      ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0 < n →
        (μ + Center.rho H Δ) ((rootSystem H).coroot a) ≠ (n : K) :=
  ⟨antidominant_of_self_dual H Δ μ, AntidominantProjectiveDuality.self_dual_of_integral_antidominant H Δ μ hμ⟩

end BGG.ProjectiveSelfDualConverse
