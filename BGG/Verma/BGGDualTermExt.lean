import BGG.Verma.WeakBGGRegularSplitting
import BGG.CategoryO.StandardFiltrationHomMultiplicity
import BGG.CategoryO.StandardFiltrationDualExt

noncomputable section
namespace BGG.Verma.BGGDualTermExt
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
local instance : EnoughProjectives (CategoryO.{u,u,u} K L H (nPos H Δ)) := CategoryO.enoughProjectives H Δ
local instance : HasExt.{u} (CategoryO.{u,u,u} K L H (nPos H Δ)) := hasExt_of_enoughProjectives _

def term (j : ℕ) := (CategoryODuality.functor H Δ τ hτ).obj
  (Opposite.op (WeakBGGRegularSplitting.termObj H Δ lam hlam j))

def source (w : (rootSystem H).weylGroup) :=
  NativeVermaExtensions.vermaObj H Δ (Center.dotAction H Δ w.val lam)

/-- A nonzero morphism into a dual remains nonzero under contravariant transpose. -/
private theorem transpose_ne_zero {X Y : CategoryO.{u,u,u} K L H (nPos H Δ)}
    (f : X ⟶ (CategoryODuality.functor H Δ τ hτ).obj (Opposite.op Y)) (hf : f ≠ 0) :
    ∃ g : Y ⟶ (CategoryODuality.functor H Δ τ hτ).obj (Opposite.op X), g ≠ 0 := by
  let D := CategoryODuality.functor H Δ τ hτ
  let e := CategoryODuality.evalIso H Δ τ hτ Y
  refine ⟨e.hom ≫ D.map f.op, ?_⟩
  intro h
  apply hf
  apply Quiver.Hom.op_inj
  apply D.map_injective
  have hzero : (0 : X ⟶ D.obj (Opposite.op Y)).op = 0 := rfl
  rw [hzero,Functor.map_zero]
  apply (cancel_epi e.hom).mp
  exact h.trans (Limits.comp_zero (f := e.hom)).symm

private theorem oppositeHom_rank (j : ℕ) (w : (rootSystem H).weylGroup) :
    finrank K (WeakBGGRegularSplitting.termObj H Δ lam hlam j ⟶
      HighestWeightDuality.dualVermaObj H Δ τ hτ (Center.dotAction H Δ w.val lam)) =
      if j = RootWords.length (rootSystem H) Δ w then 1 else 0 := by
  obtain ⟨F,hF,_⟩ := WeakBGGRegularSplitting.exists_regularFlag H Δ lam hlam j
  exact (StandardFiltration.finrank_hom_dualVerma_eq_multiplicity H Δ τ hτ _ F _).trans (hF w)

theorem hom_off (j : ℕ) (w : (rootSystem H).weylGroup) (h : j ≠ RootWords.length (rootSystem H) Δ w) :
    Subsingleton (source H Δ lam w ⟶ term H Δ τ hτ lam hlam j) := by
  letI := categoryO_hom_finite H Δ (WeakBGGRegularSplitting.termObj H Δ lam hlam j)
    (HighestWeightDuality.dualVermaObj H Δ τ hτ (Center.dotAction H Δ w.val lam))
  have hr := oppositeHom_rank H Δ τ hτ lam hlam j w
  rw [if_neg h] at hr
  have hv := Module.finrank_zero_iff.mp hr
  apply subsingleton_of_forall_eq 0
  intro f
  by_contra hf
  obtain ⟨g,hg⟩ := transpose_ne_zero H Δ τ hτ f hf
  exact hg (@Subsingleton.elim _ hv g 0)

theorem hom_on (w : (rootSystem H).weylGroup) :
    ∃ f : source H Δ lam w ⟶ term H Δ τ hτ lam hlam (RootWords.length (rootSystem H) Δ w), f ≠ 0 := by
  let j := RootWords.length (rootSystem H) Δ w
  let A := WeakBGGRegularSplitting.termObj H Δ lam hlam j
  let B := HighestWeightDuality.dualVermaObj H Δ τ hτ (Center.dotAction H Δ w.val lam)
  have hr : finrank K (A ⟶ B) = 1 := by simpa [j,A,B] using oppositeHom_rank H Δ τ hτ lam hlam j w
  have hn : Nontrivial (A ⟶ B) := by
    by_contra h
    letI : Subsingleton (A ⟶ B) := not_nontrivial_iff_subsingleton.mp h
    rw [Module.finrank_zero_of_subsingleton] at hr
    omega
  obtain ⟨f,hf⟩ := exists_ne (0 : A ⟶ B)
  exact transpose_ne_zero H Δ τ hτ f hf

theorem ext_positive (j k : ℕ) (w : (rootSystem H).weylGroup) :
    Subsingleton (Ext (source H Δ lam w) (term H Δ τ hτ lam hlam j) (k+1)) := by
  obtain ⟨F,_,_⟩ := WeakBGGRegularSplitting.exists_regularFlag H Δ lam hlam j
  exact StandardFiltration.ext_succ_dual_standardFiltration_subsingleton H Δ τ hτ
    (source H Δ lam w) (WeakBGGRegularSplitting.termObj H Δ lam hlam j)
    (StandardFiltration.single _ (LinearEquiv.refl _ _)) F k

end BGG.Verma.BGGDualTermExt
