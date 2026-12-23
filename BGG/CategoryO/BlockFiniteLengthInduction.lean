import BGG.CategoryO.CentralProjective
import BGG.CategoryO.CentralDuality
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! A natural transformation of exact functors on a central block is detected on its simples. -/
noncomputable section
namespace BGG.BlockFiniteLengthInduction
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CategoryO
open scoped ModuleCat.Algebra
universe u v w
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
  {C : Type v} [Category.{w} C] [Abelian C]
  {F G : CentralCategory H Δ χ ⥤ C}
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
local notation "U" => UniversalEnvelopingAlgebra K L
set_option maxHeartbeats 1600000

/-- If the components on the simple underlying modules are isomorphisms,
all components of a natural transformation of exact functors are isomorphisms. -/
theorem isIso_app (a : F ⟶ G)
    (hs : ∀ X : CentralCategory H Δ χ, IsSimpleModule U X.obj → IsIso (a.app X))
    (X : CentralCategory H Δ χ) : IsIso (a.app X) := by
  classical
  have aux : ∀ {M : Type u} [AddCommGroup M] [Module U M],
      IsFiniteLength U M → ∀ hM : centralCategoryProperty H Δ χ (ModuleCat.of U M),
        IsIso (a.app ⟨ModuleCat.of U M,hM⟩) := by
    intro M _ _ hM
    induction hM with
    | of_subsingleton =>
      intro h
      let T : CentralCategory H Δ χ := ⟨ModuleCat.of U _,h⟩
      have hz : IsZero T := by
        apply (IsZero.iff_id_eq_zero _).mpr
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact Subsingleton.elim _ _
      exact (Functor.map_isZero F hz).isIso (Functor.map_isZero G hz) _
    | @of_simple_quotient Y _ _ Q _ hQ ih =>
      intro hY
      let h₁ := centralBlockProperty_submodule H Δ χ (ModuleCat.of U Y) hY Q
      letI : Epi (ModuleCat.ofHom Q.mkQ) := (ModuleCat.epi_iff_surjective _).mpr Q.mkQ_surjective
      let h₃ := (centralCategoryProperty H Δ χ).prop_of_epi (ModuleCat.ofHom Q.mkQ) hY
      let A : CentralCategory H Δ χ := ⟨ModuleCat.of U Q,h₁⟩
      let B : CentralCategory H Δ χ := ⟨ModuleCat.of U Y,hY⟩
      let D : CentralCategory H Δ χ := ⟨ModuleCat.of U (Y ⧸ Q),h₃⟩
      let f : A ⟶ B := ObjectProperty.homMk (ModuleCat.ofHom Q.subtype)
      let g : B ⟶ D := ObjectProperty.homMk (ModuleCat.ofHom Q.mkQ)
      let S := ShortComplex.mk f g (by
        apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext
        intro x
        exact (Submodule.Quotient.mk_eq_zero Q).mpr x.property)
      have he : S.ShortExact := by
        apply ShortExact.reflects_shortExact_of_faithful (centralCategoryInclusion H Δ χ)
        apply ModuleCat.shortComplex_shortExact
        · change Function.Exact Q.subtype Q.mkQ
          intro x
          exact ⟨fun hx => ⟨⟨x,(Submodule.Quotient.mk_eq_zero Q).mp hx⟩,rfl⟩,
            fun ⟨y,hy⟩ => (Submodule.Quotient.mk_eq_zero Q).mpr (hy ▸ y.property)⟩
        · exact Subtype.val_injective
        · exact Q.mkQ_surjective
      exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' (S.mapNatTrans a)
        (he.map_of_exact F) (he.map_of_exact G) (ih h₁) (hs D inferInstance)
  rcases X with ⟨M,hM⟩
  exact aux ((show IsInCategoryO K L H (nPos H Δ) M from hM.1).isFiniteLength H Δ) hM

end BGG.BlockFiniteLengthInduction
