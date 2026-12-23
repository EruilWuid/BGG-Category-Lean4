import BGG.CategoryO.DualIndecomposable
import BGG.CategoryO.StandardFiltrationCriterion
import BGG.CategoryO.ProjectiveClassification
import BGG.CategoryO.LoewySocleSeries

/-! The native indecomposable injectives and essential simple embeddings of §3.9. -/
set_option Elab.async false
noncomputable section
namespace BGG.InjectiveClassification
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
open Opposite CategoryTheory.Limits
open StandardFiltrationCriterion CategoryODuality ProjectiveClassification
attribute [local instance] criterion_noetherian
local notation "D" => chevalleyEquivalence H Δ
local notation "dual" => obj H Δ (τ) (hτ)
local notation "S₀" => NativeVermaExtensions.simpleObj H Δ
local notation "proj" => ProjectiveClassification.P H Δ
local notation "cover" => simpleCover H Δ


def Q (μ : Wt) : CategoryO.{u,u,u} K L H (nPos H Δ) := dual (proj μ)

theorem Q_injective (μ : Wt) : Injective (Q H Δ μ) := by
  let : Projective (proj μ) := P_projective H Δ μ
  exact ((D).map_injective_iff (op (proj μ))).mpr inferInstance

theorem Q_indecomposable (μ : Wt) : ModuleIndecomposable U (Q H Δ μ).obj :=
  dual_indecomposable H Δ (proj μ) (P_indecomposable H Δ μ)

/-- The embedding into the dual of the projective cover. -/
def hullMap (μ : Wt) : S₀ μ ⟶ Q H Δ μ :=
  (simpleDualIso H Δ (τ) (hτ) μ).inv ≫ (D).functor.map (cover μ).q.op

theorem hullMap_mono (μ : Wt) : Mono (hullMap H Δ μ) := by
  let : Epi (cover μ).q := (categoryO_epi_iff_surjective H (nPos H Δ) _).mpr (cover μ).surjective
  let : Mono (cover μ).q.op := CategoryTheory.op_mono_of_epi (cover μ).q
  let : Mono ((D).functor.map (cover μ).q.op) := (D).functor.map_mono _
  unfold hullMap
  infer_instance

/-- An endomorphism fixing the simple inclusion is monic. This uses
essentiality of the original projective cover. -/
theorem mono_of_fixes_hull (μ : Wt) (e : Q H Δ μ ⟶ Q H Δ μ)
    (he : hullMap H Δ μ ≫ e = hullMap H Δ μ) : Mono e := by
  let F := (D).functor
  let b : proj μ ⟶ proj μ := (F.preimage (X := op (proj μ)) (Y := op (proj μ)) e).unop
  have hb : F.map b.op = e := by simp [b]
  have hq : b ≫ (cover μ).q = (cover μ).q := by
    apply Quiver.Hom.op_inj
    apply F.map_injective
    rw [op_comp,F.map_comp,hb]
    apply (cancel_epi (simpleDualIso H Δ (τ) (hτ) μ).inv).mp
    rw [← Category.assoc]
    exact he
  have hs : Function.Surjective b.hom := (cover μ).essential.surjective_of_comp H Δ b
    (by rw [hq]; exact (cover μ).surjective)
  let : Epi b := (categoryO_epi_iff_surjective H (nPos H Δ) b).mpr hs
  let : Mono b.op := CategoryTheory.op_mono_of_epi b
  rw [← hb]
  exact F.map_mono _

/-- The simple inclusion is essential in the categorical sense. -/
theorem hull_essential (μ : Wt) {Y : CategoryO.{u,u,u} K L H (nPos H Δ)}
    (g : Q H Δ μ ⟶ Y) (hg : Mono (hullMap H Δ μ ≫ g)) : Mono g := by
  let := Q_injective H Δ μ
  obtain ⟨r,hr⟩ := Injective.factors (hullMap H Δ μ) (hullMap H Δ μ ≫ g)
  have hm : Mono (g ≫ r) := mono_of_fixes_hull H Δ μ _
    (by rw [← Category.assoc,hr])
  exact mono_of_mono g r

theorem existsUnique_injective_weight (X : CategoryO.{u,u,u} K L H (nPos H Δ)) [Injective X]
    (hx : ModuleIndecomposable U X.obj) : ∃! μ : Wt, Nonempty (X ≅ Q H Δ μ) := by
  let F := (D).functor
  let : Projective (dual X) := ((D).map_projective_iff (op X)).mpr inferInstance
  obtain ⟨μ,⟨e⟩,hu⟩ := existsUnique_projective_weight H Δ (dual_indecomposable H Δ X hx)
  refine ⟨μ,⟨evalIso H Δ (τ) (hτ) X ≪≫ F.mapIso e.symm.op⟩,?_⟩
  rintro ν ⟨a⟩
  exact hu ν ⟨F.mapIso a.symm.op ≪≫ (evalIso H Δ (τ) (hτ) (proj ν)).symm⟩

end BGG.InjectiveClassification
