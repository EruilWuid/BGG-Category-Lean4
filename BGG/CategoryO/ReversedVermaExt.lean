import BGG.CategoryO.TwoWeightDiagram
import BGG.CategoryO.StandardFiltrationCriterion

/-! Reversing the arguments in the Ext vanishing theorem of §3.3(d). -/
set_option Elab.async false
noncomputable section
namespace BGG.TwoWeight
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "hτ" => Chevalley.rootAntiInvolution_cartan H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
open CategoryODuality
local notation "F" => CategoryTheory.Equivalence.functor (chevalleyEquivalence H Δ)
local notation "VM" => CategoryO.vermaObject H Δ
local notation "L₀" => NativeVermaExtensions.simpleObj H Δ
local notation "P" => ProjectiveClassification.P H Δ
open ProjectiveClassification
local notation "cc" => Center.centralCharacter H Δ
local notation "cov" => simpleCover H Δ
local notation "DV" => HighestWeightDuality.dualVermaObj H Δ (τ) (hτ)
variable {lam μ : H →ₗ[K] K}

attribute [local instance] StandardFiltrationCriterion.criterion_noetherian
  StandardFiltrationCriterion.criterion_enoughProjectives StandardFiltrationCriterion.criterion_hasExt

/-- The lower Verma is already simple. -/
theorem Pair.lower_iso (h : Pair H Δ lam μ) : Nonempty (VM μ ≅ L₀ μ) := by
  let : IsSimpleModule U (Verma.Space H Δ μ) := h.simple
  let f := (Verma.maximalSubmodule H Δ μ).mkQ
  have hf : f ≠ 0 := by
    intro hz
    exact Verma.simpleGenerator_ne_zero H Δ μ (LinearMap.congr_fun hz (Verma.generator H Δ μ))
  exact ⟨ObjectProperty.isoMk _ (LinearEquiv.ofBijective f
    ⟨LinearMap.injective_of_ne_zero hf,(Verma.maximalSubmodule H Δ μ).mkQ_surjective⟩).toModuleIso⟩

theorem Pair.lower_dual_iso (h : Pair H Δ lam μ) : Nonempty (VM μ ≅ DV μ) := by
  obtain ⟨a⟩ := h.lower_iso H Δ
  let s := StandardFiltrationCriterion.simpleDualIso H Δ (τ) (hτ) μ
  exact ⟨a ≪≫ s.symm ≪≫ (F).mapIso a.op⟩

/-- Witness a genuinely nonzero class in Ext¹(dual Verma, Verma). -/
theorem Pair.reversed_ext (h : Pair H Δ lam μ) :
    Nontrivial (Ext (DV μ) (VM lam) 1) := by
  obtain ⟨i,p,hi,hp,he,hn⟩ := h.cover_sequence H Δ
  obtain ⟨a⟩ := h.lower_dual_iso H Δ
  let j : VM lam ⟶ P μ := ObjectProperty.homMk (ModuleCat.ofHom i)
  let q : P μ ⟶ VM μ := ObjectProperty.homMk (ModuleCat.ofHom p)
  let g := q ≫ a.hom
  have ha := (categoryO_mono_iff_injective H (nPos H Δ) a.hom).mp inferInstance
  have hg : Function.Surjective g.hom.hom :=
    ((categoryO_epi_iff_surjective H (nPos H Δ) a.hom).mp inferInstance).comp hp
  have hex : Function.Exact j.hom.hom g.hom.hom := by
    intro x
    change a.hom.hom.hom (p x) = 0 ↔ _
    rw [map_eq_zero_iff _ ha]
    exact he x
  let T := ShortComplex.mk j g (by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => (hex _).mpr ⟨x,rfl⟩)
  have hT : T.ShortExact := by
    apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
      (categoryOInclusion K L H (nPos H Δ))
    exact ModuleCat.shortComplex_shortExact _ hex hi hg
  refine ⟨⟨hT.extClass,0,?_⟩⟩
  intro hz
  obtain ⟨s⟩ := (extClass_eq_zero_iff_splitting hT).mp hz
  exact hn ⟨s.r.hom.hom,congrArg (fun u : VM lam ⟶ VM lam => u.hom.hom) s.f_r⟩

end BGG.TwoWeight
