import BGG.CategoryO.VermaExtensionBruhat
import BGG.CategoryO.StandardFiltrationDualExt
import BGG.CategoryO.ExtSplitting

noncomputable section
namespace BGG.SameLengthVermaFlags
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra ZeroObject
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

open StandardFiltration

/-- Each actual flag extension splits when all labels have one Weyl length. -/
theorem flagStep_splits (M : CategoryO.{u,u,u} K L H (nPos H Δ))
    (F : VermaFiltration (M := M.obj) H Δ) (lam : H →ₗ[K] K)
    (hlam : DominantIntegral H Δ lam) (w : Fin F.length → (rootSystem H).weylGroup)
    (hw : ∀ i, F.label i = Center.dotAction H Δ (w i).val lam)
    (hlen : ∀ i j, Weight.weylLength H Δ (w i) = Weight.weylLength H Δ (w j))
    (i : Fin F.length) : Nonempty (flagStepSequence H Δ M F i).Splitting := by
  let X := NativeVermaExtensions.vermaObj H Δ (F.label i)
  have vanish (j : ℕ) (hj : j ≤ F.length) :
      Subsingleton (Ext X (flagStepObj H Δ M F j) 1) := by
    induction j with
    | zero =>
      apply target_ext_subsingleton_of_id_eq_zero
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact F.zero.le x.property
    | succ j ih =>
      let k : Fin F.length := ⟨j, by omega⟩
      letI := ih (by omega)
      letI : Subsingleton (Ext X (NativeVermaExtensions.vermaObj H Δ (F.label k)) 1) := by
        dsimp only [X]
        rw [hw i, hw k]
        apply VermaExtensionBruhat.verma_ext_one_subsingleton_of_not_strict_bruhat H Δ lam hlam
        rintro ⟨hbr, hne⟩
        have hlt := (Weight.weylBruhatLE_eq_or_length_lt H Δ hbr).resolve_left hne
        exact (ne_of_lt hlt) (hlen k i)
      exact target_ext_subsingleton_of_ends X (flagStepSequence_shortExact H Δ M F k) 1
  letI := vanish i.val (Nat.le_of_lt i.isLt)
  exact (extClass_eq_zero_iff_splitting (flagStepSequence_shortExact H Δ M F i)).mp
    (Subsingleton.elim _ _)

open CategoryTheory.Limits

/-- The left-associated biproduct of the first j factors in their flag order. -/
def factorSum (M : CategoryO.{u,u,u} K L H (nPos H Δ))
    (F : VermaFiltration (M := M.obj) H Δ) :
    (j : ℕ) → j ≤ F.length → CategoryO.{u,u,u} K L H (nPos H Δ)
  | 0, _ => 0
  | j+1, hj => factorSum M F j (by omega) ⊞
      NativeVermaExtensions.vermaObj H Δ (F.label ⟨j, by omega⟩)

/-- An actual same-length flag yields an isomorphism with its ordered factor sum. -/
def isoFactorSum (M : CategoryO.{u,u,u} K L H (nPos H Δ))
    (F : VermaFiltration (M := M.obj) H Δ) (lam : H →ₗ[K] K)
    (hlam : DominantIntegral H Δ lam) (w : Fin F.length → (rootSystem H).weylGroup)
    (hw : ∀ i, F.label i = Center.dotAction H Δ (w i).val lam)
    (hlen : ∀ i j, Weight.weylLength H Δ (w i) = Weight.weylLength H Δ (w j)) :
    M ≅ factorSum H Δ M F F.length le_rfl := by
  have partialIso (j : ℕ) (hj : j ≤ F.length) :
      flagStepObj H Δ M F j ≅ factorSum H Δ M F j hj := by
    induction j with
    | zero =>
      unfold factorSum; apply IsZero.isoZero
      apply (IsZero.iff_id_eq_zero _).mpr
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact F.zero.le x.property
    | succ j ih =>
      let i : Fin F.length := ⟨j, by omega⟩
      let sp := (flagStep_splits H Δ M F lam hlam w hw hlen i).some
      exact sp.isoBinaryBiproduct ≪≫ biprod.mapIso (ih (by omega)) (Iso.refl _)
  let topIso : flagStepObj H Δ M F F.length ≅ M :=
    ObjectProperty.isoMk _ (LinearEquiv.ofTop (F.step F.length) F.exhaustive).toModuleIso
  exact topIso.symm ≪≫ partialIso F.length le_rfl

end BGG.SameLengthVermaFlags