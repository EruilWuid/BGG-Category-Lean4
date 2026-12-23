import BGG.CategoryO.VermaExtensionLinkage
import BGG.Weight.DominantDotBruhat

/-! Humphreys 6.5(b) for actual dominant integral dot-orbit weights. -/
noncomputable section
namespace BGG.VermaExtensionBruhat
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local instance extensionBruhat_enoughProjectives :
    EnoughProjectives (CategoryO.{u,u,u} K L H (nPos H Δ)) := CategoryO.enoughProjectives H Δ
local instance extensionBruhat_hasExt : HasExt.{u} (CategoryO.{u,u,u} K L H (nPos H Δ)) :=
  hasExt_of_enoughProjectives.{u} (CategoryO.{u,u,u} K L H (nPos H Δ))

/-- A nonzero Ext-one class from M(w' dot lam) to M(w dot lam) forces w < w'
in actual Bruhat order, and strictly increases actual Weyl length. -/
theorem strict_bruhat_of_verma_ext_one_ne_zero (lam : H →ₗ[K] K)
    (hlam : DominantIntegral H Δ lam) (w w' : (rootSystem H).weylGroup)
    (e : Ext (NativeVermaExtensions.vermaObj H Δ (Center.dotAction H Δ w'.val lam))
      (NativeVermaExtensions.vermaObj H Δ (Center.dotAction H Δ w.val lam)) 1)
    (he : e ≠ 0) :
    Weight.WeylBruhatLE H Δ w w' ∧ w ≠ w' ∧
      Weight.weylLength H Δ w < Weight.weylLength H Δ w' := by
  obtain ⟨hlink, hne⟩ := VermaExtensionLinkage.strongLinkage_and_ne_of_verma_ext_one_ne_zero
    H Δ _ _ e he
  have hbr := (Weight.dominant_strongLinkage_iff_weylBruhatLE H Δ hlam w' w).mp hlink
  have hww : w ≠ w' := by
    intro h
    subst w'
    exact hne rfl
  refine ⟨hbr, hww, ?_⟩
  exact (Weight.weylBruhatLE_eq_or_length_lt H Δ hbr).resolve_left hww

/-- The contrapositive actual Ext vanishing criterion on a dominant integral orbit. -/
theorem verma_ext_one_subsingleton_of_not_strict_bruhat (lam : H →ₗ[K] K)
    (hlam : DominantIntegral H Δ lam) (w w' : (rootSystem H).weylGroup)
    (hn : ¬ (Weight.WeylBruhatLE H Δ w w' ∧ w ≠ w')) :
    Subsingleton (Ext
      (NativeVermaExtensions.vermaObj H Δ (Center.dotAction H Δ w'.val lam))
      (NativeVermaExtensions.vermaObj H Δ (Center.dotAction H Δ w.val lam)) 1) := by
  apply subsingleton_of_forall_eq 0
  intro e
  by_contra he
  obtain ⟨hbr, hne, _⟩ := strict_bruhat_of_verma_ext_one_ne_zero H Δ lam hlam w w' e he
  exact hn ⟨hbr, hne⟩
end BGG.VermaExtensionBruhat
