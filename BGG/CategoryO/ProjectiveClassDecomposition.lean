import BGG.CategoryO.ProjectiveGrothendieckBasis
import BGG.CategoryO.ProjectiveDecomposition

/-! Tracking the class and the actual finite cover decomposition together
for the character classification in §3.10. -/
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


def objectClass (X : CategoryO.{u,u,u} K L H (nPos H Δ)) : G :=
  classOf (CharacterObject.of (M:=X.obj) X.property)

theorem class_add_of_verma {X Y : CategoryO.{u,u,u} K L H (nPos H Δ)}
    (μ : Wt) (he : vermaMultiplicity H Δ X.property =
      vermaMultiplicity H Δ (P₀ μ).property + vermaMultiplicity H Δ Y.property) :
    objectClass H Δ X = projectiveClass H Δ μ + objectClass H Δ Y := by
  apply (characterEquiv H Δ).injective
  apply (vermaCharacterBasis H Δ).repr.injective
  rw [map_add,map_add,objectClass,objectClass,projectiveClass,
    characterEquiv_classOf,characterEquiv_classOf,characterEquiv_classOf]
  exact he

theorem cover_decomposition_class (X : CategoryO.{u,u,u} K L H (nPos H Δ)) [Projective X] :
    ∃ (I : Type) (_t : Fintype I) (a : I → Wt),
      Nonempty (X.obj ≃ₗ[U] ((i : I) → (P₀ (a i)).obj)) ∧
      objectClass H Δ X = ∑ i, projectiveClass H Δ (a i) := by
  have aux (n : ℕ) (Y : CategoryO.{u,u,u} K L H (nPos H Δ)) [Projective Y]
      (F : VermaFiltration (M := Y.obj) H Δ) (hn : F.length = n) :
      ∃ (I : Type) (_t : Fintype I) (a : I → Wt),
        Nonempty (Y.obj ≃ₗ[U] ((i : I) → (P₀ (a i)).obj)) ∧
        objectClass H Δ Y = ∑ i, projectiveClass H Δ (a i) := by
    induction n using Nat.strong_induction_on generalizing Y with
    | h n ih =>
      rcases subsingleton_or_nontrivial Y.obj with hy|hy
      · let a : Empty → Wt := Empty.elim
        refine ⟨Empty,inferInstance,a,?_,?_⟩
        · let f : Y.obj →ₗ[U] ((i : Empty) → (P₀ (a i)).obj) := 0
          exact ⟨LinearEquiv.ofBijective f
            ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩⟩
        · rw [Fintype.sum_empty]
          let : Subsingleton (CharacterObject.of Y.property).carrier := hy
          exact classOf_eq_zero_of_subsingleton H Δ (CharacterObject.of Y.property)
      · obtain ⟨μ,q,hq⟩ := exists_nonzero_simple_quotient H Δ Y
        obtain ⟨Z,hz,⟨e⟩,he⟩ := split_cover_of_simple_quotient H Δ Y μ q hq
        let := hz
        obtain ⟨A⟩ := CategoryO.projective_has_vermaFiltration H Δ Z
        have hlt := flag_length_add H Δ μ F A he
        obtain ⟨I,t,a,⟨d⟩,hc⟩ := ih A.length (hlt.trans_eq hn) Z A rfl
        let a' : Option I → Wt := fun i => i.elim μ a
        let E := LinearEquiv.piOptionEquivProd U (M := fun i : Option I => (P₀ (a' i)).obj)
        refine ⟨Option I,inferInstance,a',
          ⟨(e.trans ((LinearEquiv.refl U (P₀ μ).obj).prodCongr d)).trans E.symm⟩,?_⟩
        rw [class_add_of_verma H Δ μ he,hc,Fintype.sum_option]
        rfl
  obtain ⟨F⟩ := CategoryO.projective_has_vermaFiltration H Δ X
  exact aux F.length X F rfl

end BGG.ProjectiveClassification
