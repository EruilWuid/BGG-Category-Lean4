import BGG.CategoryO.ProjectiveEnough
import BGG.CategoryO.StandardFiltrationExtensionSegments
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
theorem projectivePresentation_with_property
    (C : BGG.CategoryO.{u,v,max u v} K L H (nPos H Δ) → Prop)
    (hzero : C 0)
    (hsum : ∀ P Q, C P → C Q → C (P ⊞ Q))
    (hVerma : ∀ μ, ∃ p : ProjectivePresentation (vermaObject H Δ μ), C p.p)
    (M : BGG.CategoryO.{u,v,max u v} K L H (nPos H Δ)) :
    ∃ p : ProjectivePresentation M, C p.p := by
  let A := UniversalEnvelopingAlgebra K L
  let O := BGG.CategoryO.{u,v,max u v} K L H (nPos H Δ)
  have hM : IsInCategoryO K L H (nPos H Δ) M.obj := M.property
  letI : Module.Finite A M.obj := hM.1
  letI : IsNoetherianRing A := enveloping_isNoetherianRing
  letI : WellFoundedGT (Submodule A M.obj) := IsNoetherian.wf inferInstance
  let good (S : Submodule A M.obj) : Prop :=
    ∃ P : O, Projective P ∧ C P ∧ ∃ f : P ⟶ M, S ≤ f.hom.hom.range
  have htop : good ⊤ := by
    refine WellFoundedGT.induction_top ⟨⊥, ?_⟩ ?_
    · exact ⟨0, inferInstance, hzero, 0, bot_le⟩
    · rintro S hS ⟨P,hP,hCP,f,hf⟩
      letI : Projective P := hP
      letI : Nontrivial (M.obj ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hS
      let Y : O := ⟨ModuleCat.of A (M.obj ⧸ S),
        categoryOProperty_of_isInCategoryO H Δ (hM.quotient S)⟩
      let q : M ⟶ Y := ObjectProperty.homMk (ModuleCat.ofHom S.mkQ)
      have : Epi q := (categoryO_epi_iff_surjective H (nPos H Δ) q).mpr S.mkQ_surjective
      obtain ⟨μ,v,hv,hw⟩ := (hM.quotient S).exists_highestWeightVector H Δ
      let rlin := HighestWeightQuotient.lift H (nPos H Δ) μ hw
      let r : vermaObject H Δ μ ⟶ Y := ObjectProperty.homMk (ModuleCat.ofHom rlin)
      obtain ⟨pres,hCpres⟩ := hVerma μ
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
      refine ⟨T,hST,P ⊞ pres.p,inferInstance,hsum P pres.p hCP hCpres,biprod.desc f g,?_⟩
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
  obtain ⟨P,hP,hCP,f,hf⟩ := htop
  letI : Projective P := hP
  have : Epi f := (categoryO_epi_iff_surjective H (nPos H Δ) f).mpr
    (LinearMap.range_eq_top.mp (top_unique hf))
  exact ⟨⟨P,f⟩,hCP⟩


/-- Actual standard flags are preserved by the native binary biproduct in O. -/
theorem standardFiltration_biprod
    (P Q : BGG.CategoryO.{u,v,max u v} K L H (nPos H Δ))
    (hP : Nonempty (StandardFiltration (A:=UniversalEnvelopingAlgebra K L) (Verma.Space H Δ) P.obj))
    (hQ : Nonempty (StandardFiltration (A:=UniversalEnvelopingAlgebra K L) (Verma.Space H Δ) Q.obj)) :
    Nonempty (StandardFiltration (A:=UniversalEnvelopingAlgebra K L) (Verma.Space H Δ) (P ⊞ Q).obj) := by
  obtain ⟨F⟩ := hP
  obtain ⟨G⟩ := hQ
  let i : P ⟶ P ⊞ Q := biprod.inl
  let q : P ⊞ Q ⟶ Q := biprod.snd
  have hi := (categoryO_mono_iff_injective H (nPos H Δ) i).mp inferInstance
  have hq := (categoryO_epi_iff_surjective H (nPos H Δ) q).mp inferInstance
  refine ⟨StandardFiltration.ofExact F G i.hom.hom q.hom.hom hi hq ?_⟩
  intro x
  constructor
  · intro hx
    refine ⟨(biprod.fst : P ⊞ Q ⟶ P).hom x, ?_⟩
    have he := congrArg (fun t : P ⊞ Q ⟶ P ⊞ Q => t.hom x)
      (biprod.total (X:=P) (Y:=Q))
    change i.hom ((biprod.fst : P ⊞ Q ⟶ P).hom x) +
      (biprod.inr : Q ⟶ P ⊞ Q).hom (q.hom x) = x at he
    rw [hx, map_zero, add_zero] at he
    exact he
  · rintro ⟨p,rfl⟩
    exact congrArg (fun t : P ⟶ Q => t.hom p) (biprod.inl_snd (X:=P) (Y:=Q))

/-- Every O object has a genuine Verma-flagged native projective presentation. -/
theorem projectivePresentation_with_filtration
    (M : BGG.CategoryO.{u,v,max u v} K L H (nPos H Δ)) :
    ∃ p : ProjectivePresentation M,
      Nonempty (StandardFiltration (A:=UniversalEnvelopingAlgebra K L) (Verma.Space H Δ) p.p.obj) := by
  apply projectivePresentation_with_property H Δ
    (fun P => Nonempty (StandardFiltration (A:=UniversalEnvelopingAlgebra K L) (Verma.Space H Δ) P.obj))
    ?_ (standardFiltration_biprod H Δ) (verma_projectivePresentation_with_filtration H Δ) M
  let O := BGG.CategoryO.{u,v,max u v} K L H (nPos H Δ)
  letI : Subsingleton (0 : O).obj := ModuleCat.subsingleton_of_isZero
    ((categoryOInclusion K L H (nPos H Δ)).map_isZero (isZero_zero O))
  exact ⟨StandardFiltration.ofSubsingleton⟩
end BGG.CategoryO

