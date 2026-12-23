import BGG.CategoryO.ProjectiveClassDecomposition

/-! Corollary §3.10. Arbitrary projective objects, including the zero
object, are determined up to isomorphism by their formal characters. -/
set_option Elab.async false
noncomputable section
namespace BGG.ProjectiveClassification
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open GrothendieckGroup
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "P₀" => P H Δ
local notation "G" => GrothendieckGroup H Δ
local notation "b" => projectiveBasis H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000


theorem match_cover_labels {I J : Type} [Fintype I] [Fintype J] (a : I → Wt) (d : J → Wt)
    (he : ∑ i, projectiveClass H Δ (a i) = ∑ j, projectiveClass H Δ (d j)) :
    ∃ e : I ≃ J, ∀ i, d (e i) = a i := by
  have h : ∑ i, b (a i) = ∑ j, b (d j) := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum,projectiveBasis_val] using he
  have hc (μ : Wt) : Fintype.card {i : I // a i = μ} = Fintype.card {j : J // d j = μ} := by
    have hz := congrArg ((b).coord μ) h
    simp only [map_sum,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,
      Finset.sum_boole] at hz
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact_mod_cast hz
  let f (μ : Wt) := Fintype.equivOfCardEq (hc μ)
  exact ⟨Equiv.ofFiberEquiv f,Equiv.ofFiberEquiv_map f⟩

theorem iso_of_projective_class (X Y : CategoryO.{u,u,u} K L H (nPos H Δ))
    [Projective X] [Projective Y] (he : objectClass H Δ X = objectClass H Δ Y) :
    Nonempty (X ≅ Y) := by
  obtain ⟨I,_,a,⟨eX⟩,hX⟩ := cover_decomposition_class H Δ X
  obtain ⟨J,_,d,⟨eY⟩,hY⟩ := cover_decomposition_class H Δ Y
  obtain ⟨e,he'⟩ := match_cover_labels H Δ a d (hX.symm.trans (he.trans hY))
  let f (i : I) : (P₀ (a i)).obj ≃ₗ[U] (P₀ (d (e i))).obj := by
    rw [he' i]
  let g := (LinearEquiv.piCongrRight f).trans
    (LinearEquiv.piCongrLeft U (fun j : J => (P₀ (d j)).obj) e)
  exact ⟨ObjectProperty.isoMk _ ((eX.trans g).trans eY.symm).toModuleIso⟩

theorem projective_iso_iff_character (X Y : CategoryO.{u,u,u} K L H (nPos H Δ))
    [Projective X] [Projective Y] :
    Nonempty (X ≅ Y) ↔ formalCharacter H X.obj = formalCharacter H Y.obj := by
  constructor
  · rintro ⟨e⟩
    exact formalCharacter_eq_of_equiv ((categoryOInclusion K L H (nPos H Δ)).mapIso e).toLinearEquiv
  · intro he
    apply iso_of_projective_class
    apply (characterEquiv H Δ).injective
    rw [objectClass,objectClass,characterEquiv_classOf,characterEquiv_classOf]
    exact Subtype.ext he

end BGG.ProjectiveClassification
