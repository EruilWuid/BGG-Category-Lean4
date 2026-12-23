import BGG.CategoryO.ProjectiveEnoughVerma
import Mathlib.CategoryTheory.Preadditive.Biproducts

noncomputable section
namespace BGG.CategoryO
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open ZeroObject
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {K : Type u} {L : Type v} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Projective presentations of Vermas generate presentations of all O objects.
Noetherianity terminates the process of adjoining a lifted highest-weight vector. -/
theorem projectivePresentation_of_verma_presentations
    (hVerma : ∀ μ, Nonempty (ProjectivePresentation (vermaObject H Δ μ)))
    (M : BGG.CategoryO.{u,v,max u v} K L H (nPos H Δ)) :
    Nonempty (ProjectivePresentation M) := by
  let A := UniversalEnvelopingAlgebra K L
  let O := BGG.CategoryO.{u,v,max u v} K L H (nPos H Δ)
  have hM : IsInCategoryO K L H (nPos H Δ) M.obj := M.property
  letI : Module.Finite A M.obj := hM.1
  letI : IsNoetherianRing A := enveloping_isNoetherianRing
  letI : WellFoundedGT (Submodule A M.obj) := IsNoetherian.wf inferInstance
  let good (S : Submodule A M.obj) : Prop :=
    ∃ P : O, Projective P ∧ ∃ f : P ⟶ M, S ≤ f.hom.hom.range
  have htop : good ⊤ := by
    refine WellFoundedGT.induction_top ⟨⊥, ?_⟩ ?_
    · exact ⟨0, inferInstance, 0, bot_le⟩
    · rintro S hS ⟨P,hP,f,hf⟩
      letI : Projective P := hP
      letI : Nontrivial (M.obj ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hS
      let Y : O := ⟨ModuleCat.of A (M.obj ⧸ S),
        categoryOProperty_of_isInCategoryO H Δ (hM.quotient S)⟩
      let q : M ⟶ Y := ObjectProperty.homMk (ModuleCat.ofHom S.mkQ)
      have : Epi q := (categoryO_epi_iff_surjective H (nPos H Δ) q).mpr S.mkQ_surjective
      obtain ⟨μ,v,hv,hw⟩ := (hM.quotient S).exists_highestWeightVector H Δ
      let rlin := HighestWeightQuotient.lift H (nPos H Δ) μ hw
      let r : vermaObject H Δ μ ⟶ Y := ObjectProperty.homMk (ModuleCat.ofHom rlin)
      obtain ⟨pres⟩ := hVerma μ
      obtain ⟨g,hg⟩ := Projective.factors (pres.f ≫ r) q
      obtain ⟨p,hp⟩ := ((categoryO_epi_iff_surjective H (nPos H Δ) pres.f).mp inferInstance)
        (Verma.generator H Δ μ)
      have hgp : S.mkQ (g.hom p) = v := by
        have he := congrArg (fun t : pres.p ⟶ Y => t.hom p) hg
        change S.mkQ (g.hom p) = rlin (pres.f.hom p) at he
        rw [hp, HighestWeightQuotient.lift_generator] at he
        exact he
      let T := S ⊔ g.hom.hom.range
      have hST : S < T := by
        refine lt_of_le_of_ne le_sup_left ?_
        intro he
        have hpT : g.hom p ∈ T := Submodule.mem_sup_right ⟨p,rfl⟩
        have hpS : g.hom p ∈ S := he ▸ hpT
        exact hv (hgp.symm.trans ((Submodule.Quotient.mk_eq_zero S).mpr hpS))
      refine ⟨T,hST,P ⊞ pres.p,inferInstance,biprod.desc f g,?_⟩
      apply sup_le
      · apply le_trans hf
        intro x hx
        obtain ⟨p,hp⟩ := hx
        refine ⟨(biprod.inl : P ⟶ P ⊞ pres.p).hom p, ?_⟩
        have he := congrArg (fun t : P ⟶ M => t.hom p) (biprod.inl_desc f g)
        exact he.trans hp
      · intro x hx
        obtain ⟨p,hp⟩ := hx
        refine ⟨(biprod.inr : pres.p ⟶ P ⊞ pres.p).hom p, ?_⟩
        have he := congrArg (fun t : pres.p ⟶ M => t.hom p) (biprod.inr_desc f g)
        exact he.trans hp
  obtain ⟨P,hP,f,hf⟩ := htop
  letI : Projective P := hP
  have : Epi f := (categoryO_epi_iff_surjective H (nPos H Δ) f).mpr
    (LinearMap.range_eq_top.mp (top_unique hf))
  exact ⟨⟨P,f⟩⟩

/-- The original split semisimple category O has enough projectives, constructed
by finite-dimensional tensor factors and dominant Verma modules. -/
theorem enoughProjectives : EnoughProjectives (BGG.CategoryO.{u,v,max u v} K L H (nPos H Δ)) where
  presentation M := projectivePresentation_of_verma_presentations H Δ
    (verma_projectivePresentation H Δ) M
end BGG.CategoryO

