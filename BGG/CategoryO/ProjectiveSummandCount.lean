import BGG.CategoryO.ProjectiveDecomposition
import BGG.CategoryO.ProjectiveMultiplicity

/-! Counting the isomorphism types in any finite indecomposable decomposition (§3.9(b)). -/
set_option Elab.async false
noncomputable section
namespace BGG.ProjectiveClassification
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
local notation "P₀" => P H Δ
local notation "S₀" => NativeVermaExtensions.simpleObj H Δ

variable {I : Type*} [Fintype I]
  (X : CategoryO.{u,u,u} K L H (nPos H Δ))
  (A : I → CategoryO.{u,u,u} K L H (nPos H Δ))
  (e : X.obj ≃ₗ[UniversalEnvelopingAlgebra K L] ((i : I) → (A i).obj))

/-- Hom out of a finite sum, expressed on native morphisms. -/
def homFromProduct (Y : CategoryO.{u,u,u} K L H (nPos H Δ)) :
    (X ⟶ Y) ≃ₗ[K] ((i : I) → (A i ⟶ Y)) := by
  let V := fun i => (A i).obj
  let a : (X.obj →ₗ[U] Y.obj) ≃ₗ[K] (((i : I) → V i) →ₗ[U] Y.obj) :=
    { toFun := fun f => f.comp e.symm.toLinearMap
      invFun := fun f => f.comp e.toLinearMap
      left_inv := fun f => LinearMap.ext (fun x => congrArg f (e.symm_apply_apply x))
      right_inv := fun f => LinearMap.ext (fun x => congrArg f (e.apply_symm_apply x))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let b := (LinearMap.lsum U (fun i => (A i).obj) K (M := Y.obj)).symm
  let c := LinearEquiv.piCongrRight (fun i =>
    (ProjectiveMultiplicity.rawHomEquiv H Δ (A i) Y.property).symm)
  exact (ProjectiveMultiplicity.rawHomEquiv H Δ X Y.property).trans (a.trans (b.trans c))

include e in
theorem summand_projective [Projective X] (i : I) : Projective (A i) := by
  let a := e.symm.toLinearMap.comp (LinearMap.single U (fun i => (A i).obj) i)
  let b := (LinearMap.proj i).comp e.toLinearMap
  have h : Retract (A i) X :=
    { i := ObjectProperty.homMk (ModuleCat.ofHom a)
      r := ObjectProperty.homMk (ModuleCat.ofHom b)
      retract := by
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change b (a x) = x
        simp [a,b] }
  exact h.projective

include e in
theorem summand_count [Projective X]
    (hi : ∀ i, ModuleIndecomposable U (A i).obj) (μ : Wt) :
    finrank K (X ⟶ S₀ μ) = Nat.card {i : I // Nonempty (A i ≅ P₀ μ)} := by
  let (i : I) : Module.Finite K (A i ⟶ S₀ μ) := categoryO_hom_finite H Δ _ _
  have hdim (i : I) : finrank K (A i ⟶ S₀ μ) =
      if Nonempty (A i ≅ P₀ μ) then 1 else 0 := by
    let := summand_projective H Δ X A e i
    obtain ⟨ν,⟨a⟩⟩ := indecomposable_projective_iso H Δ (hi i)
    have hh : Nonempty (A i ≅ P₀ μ) ↔ ν = μ :=
      ⟨fun ⟨b⟩ => (P_iso_iff H Δ ν μ).mp ⟨a.symm ≪≫ b⟩,by rintro rfl; exact ⟨a⟩⟩
    let r : (A i ⟶ S₀ μ) ≃ₗ[K] (P₀ ν ⟶ S₀ μ) :=
      { toFun := fun f => a.inv ≫ f
        invFun := fun f => a.hom ≫ f
        left_inv := by intro f; simp
        right_inv := by intro f; simp
        map_add' := by intros; simp
        map_smul' := by intros; simp [Linear.comp_smul] }
    rw [r.finrank_eq,ProjectiveHom.finrank_P_hom_simple,hh]
  rw [(homFromProduct H Δ X A e (S₀ μ)).finrank_eq,Module.finrank_pi_fintype]
  simp only [hdim,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]

theorem cover_count (a : I → Wt)
    (c : X.obj ≃ₗ[U] ((i : I) → (P₀ (a i)).obj)) (μ : Wt) :
    finrank K (X ⟶ S₀ μ) = Nat.card {i : I // a i = μ} := by
  let (i : I) : Module.Finite K (P₀ (a i) ⟶ S₀ μ) := categoryO_hom_finite H Δ _ _
  rw [(homFromProduct H Δ X (fun i => P₀ (a i)) c (S₀ μ)).finrank_eq,Module.finrank_pi_fintype]
  simp only [ProjectiveHom.finrank_P_hom_simple,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]

end BGG.ProjectiveClassification
