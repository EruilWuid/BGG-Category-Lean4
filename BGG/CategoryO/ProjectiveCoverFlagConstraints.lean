import BGG.CategoryO.ProjectiveDualVermaHom
import BGG.CategoryO.StandardFiltrationHomMultiplicity

noncomputable section
namespace BGG.ProjectiveClassification
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)

include τ hτ

/-- A projective cover's actual standard flag has no factor outside its head's upper set. -/
theorem P_flag_multiplicity_eq_zero_of_not_le (μ ν : H →ₗ[K] K)
    (F : VermaFiltration (M:=(P H Δ μ).obj) H Δ)
    (hn : ¬ WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) μ ν) :
    F.multiplicity ν = 0 := by
  letI : Subsingleton (P H Δ μ ⟶ HighestWeightDuality.dualVermaObj H Δ τ hτ ν) :=
    ⟨fun f g => (P_to_dualVerma_eq_zero_of_not_le H Δ μ ν τ hτ hn f).trans
      (P_to_dualVerma_eq_zero_of_not_le H Δ μ ν τ hτ hn g).symm⟩
  rw [← StandardFiltration.finrank_hom_dualVerma_eq_multiplicity H Δ τ hτ (P H Δ μ) F ν]
  exact Module.finrank_zero_of_subsingleton

/-- Every successive Verma factor in any standard flag of the cover lies above its head. -/
theorem P_flag_label_le (μ : H →ₗ[K] K)
    (F : VermaFiltration (M:=(P H Δ μ).obj) H Δ) (i : Fin F.length) :
    WeightLE (k:=K) (fun j : Δ.support => (rootSystem H).root j) μ (F.label i) := by
  classical
  by_contra hn
  have hz := P_flag_multiplicity_eq_zero_of_not_le H Δ τ hτ μ (F.label i) F hn
  have : Nonempty {j : Fin F.length // F.label j = F.label i} := ⟨⟨i,rfl⟩⟩
  have hp : 0 < F.multiplicity (F.label i) := Nat.card_pos
  omega

/-- The cover's own highest weight occurs exactly once in every actual standard flag. -/
theorem P_flag_self_multiplicity (μ : H →ₗ[K] K)
    (F : VermaFiltration (M:=(P H Δ μ).obj) H Δ) : F.multiplicity μ = 1 := by
  rw [← StandardFiltration.finrank_hom_dualVerma_eq_multiplicity H Δ τ hτ (P H Δ μ) F μ]
  exact finrank_P_hom_dualVerma_self H Δ τ hτ μ

/-- Equivalently, there is a unique section of an arbitrary flag labelled by the head weight. -/
theorem P_flag_existsUnique_self_label (μ : H →ₗ[K] K)
    (F : VermaFiltration (M:=(P H Δ μ).obj) H Δ) : ∃! i : Fin F.length, F.label i = μ := by
  have hc : Nat.card {i : Fin F.length // F.label i = μ} = 1 :=
    P_flag_self_multiplicity H Δ τ hτ μ F
  obtain ⟨i,hi⟩ := Nat.card_eq_one_iff_exists.mp hc
  exact ⟨i.val,i.property,fun j hj => congrArg Subtype.val (hi ⟨j,hj⟩)⟩

/-- Existence together with the constraints on the factors, using an actual submodule flag. -/
theorem P_has_constrained_vermaFiltration (μ : H →ₗ[K] K) :
    ∃ F : VermaFiltration (M:=(P H Δ μ).obj) H Δ,
      (∀ i, WeightLE (k:=K) (fun j : Δ.support => (rootSystem H).root j) μ (F.label i)) ∧
      F.multiplicity μ = 1 := by
  obtain ⟨F⟩ := P_has_vermaFiltration H Δ μ
  exact ⟨F,P_flag_label_le H Δ τ hτ μ F,P_flag_self_multiplicity H Δ τ hτ μ F⟩
end BGG.ProjectiveClassification

