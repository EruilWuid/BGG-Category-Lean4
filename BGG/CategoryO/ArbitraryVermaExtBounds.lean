import BGG.CategoryO.StrongLinkageDistance

/-! Positive Ext out of a Verma module forces a chain of actual strictly
linked highest weights. This removes the regular integral restriction on
the two vanishing bounds discussed in §§6.11 and 6.15. -/
set_option Elab.async false
noncomputable section
namespace BGG.StrongLinkageDistance
open Verma VermaFiniteProjectiveDimension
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
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
attribute [local instance] VermaHigherExtBounds.linkage_noetherian
  VermaHigherExtBounds.linkage_enoughProjectives VermaHigherExtBounds.linkage_hasExt
local notation "V" => NativeVermaExtensions.vermaObj H Δ
local notation "S" => NativeVermaExtensions.simpleObj H Δ
local notation "O" => CategoryO K L H (nPos H Δ)


theorem ext_chain (Y : CategoryO.{u,u,u} K L H (nPos H Δ)) (ν : Wt)
    (hY : ∀ η, ¬ Subsingleton (Ext (V η) Y 0) → StrongLinkage H Δ η ν)
    (μ : Wt) (n : ℕ) (h : ¬ Subsingleton (Ext (V μ) Y n)) : hasChain H Δ n μ ν := by
  induction n generalizing μ with
  | zero => exact hY μ h
  | succ n ih =>
    by_contra hno
    apply h
    apply VermaHigherExtBounds.ext_succ_of_strict_factors H Δ
    intro η hη hne
    by_contra hn
    exact hno ⟨η,hη,hne,ih η hn⟩

theorem verma_ext_chain (μ ν : Wt) (n : ℕ)
    (h : ¬ Subsingleton (Ext (V μ) (V ν) n)) : hasChain H Δ n μ ν := by
  refine ext_chain H Δ (V ν) ν ?_ μ n h
  intro η hη
  by_contra hn
  apply hη
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  have hz : f = 0 := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    by_contra hf
    exact hn ((embeds_iff_strongLinkage H Δ ν η).mp
      ⟨f.hom.hom,hom_injective H Δ _ hf⟩)
  rw [hz,Ext.mk₀_zero]

theorem simple_ext_chain (μ ν : Wt) (n : ℕ)
    (h : ¬ Subsingleton (Ext (V μ) (S ν) n)) : hasChain H Δ n μ ν := by
  refine ext_chain H Δ (S ν) ν ?_ μ n h
  intro η hη
  by_cases he : η = ν
  · subst η; exact strongLinkage_refl H Δ ν
  · exfalso
    apply hη
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    rw [SimpleExtHom.verma_simple_hom_eq_zero H Δ _ _ he f,Ext.mk₀_zero]

theorem vanish_above_distance (μ ν : Wt) (n : ℕ) (hn : distance H Δ μ ν < n) :
    Subsingleton (Ext (V μ) (V ν) n) ∧ Subsingleton (Ext (V μ) (S ν) n) := by
  constructor
  · by_contra h
    exact hn.not_ge (chain_le_distance H Δ (verma_ext_chain H Δ μ ν n h))
  · by_contra h
    exact hn.not_ge (chain_le_distance H Δ (simple_ext_chain H Δ μ ν n h))

theorem vanish_of_unlinked (μ ν : Wt) (h : ¬ StrongLinkage H Δ μ ν) (n : ℕ) :
    Subsingleton (Ext (V μ) (V ν) n) ∧ Subsingleton (Ext (V μ) (S ν) n) := by
  constructor
  · by_contra he
    exact h (linked H Δ (verma_ext_chain H Δ μ ν n he))
  · by_contra he
    exact h (linked H Δ (simple_ext_chain H Δ μ ν n he))

theorem positive_self_vanish (μ : Wt) (n : ℕ) :
    Subsingleton (Ext (V μ) (V μ) (n+1)) ∧ Subsingleton (Ext (V μ) (S μ) (n+1)) :=
  vanish_above_distance H Δ μ μ _ (by rw [distance_self];omega)

end BGG.StrongLinkageDistance
