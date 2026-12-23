import BGG.CategoryO.FiniteHom
import BGG.CategoryO.ProjectiveVerma

noncomputable section
namespace BGG.CategoryO
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped TensorProduct ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] LinearMap.instSMul LinearMap.instDistribMulAction
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
universe u v
variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The diagonal tensor product with an actual finite-dimensional object of O. -/
@[reducible] def finiteTensorObject
    (E P : BGG.CategoryO.{u,v,max u v} K L H (nPos H Δ)) [Module.Finite K E.obj] :
    BGG.CategoryO.{u,v,max u v} K L H (nPos H Δ) := by
  letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=E.obj) (N:=P.obj)
  letI := tensorEnvelopingModule_isScalarTower (K:=K) (L:=L) (M:=E.obj) (N:=P.obj)
  letI := tensorEnvelopingModule_smulCommClass (K:=K) (L:=L) (M:=E.obj) (N:=P.obj)
  refine ⟨ModuleCat.of (UniversalEnvelopingAlgebra K L) (E.obj ⊗[K] P.obj), ?_⟩
  exact categoryOProperty_of_isInCategoryO H Δ
    (IsInCategoryO.tensor_finite_weight H (nPos H Δ) E.property.2.1 P.property)

/-- Tensor-Hom adjunction transfers projectivity once its right adjoint lands in O.
The proof actually lifts each morphism through each epi. -/
theorem finiteTensorObject_projective_of_internalHom
    (E P : BGG.CategoryO.{u,v,max u v} K L H (nPos H Δ)) [Module.Finite K E.obj]
    [Projective P]
    (hHom : ∀ X : BGG.CategoryO.{u,v,max u v} K L H (nPos H Δ),
      letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E.obj) (M:=X.obj)
      letI := internalHomEnvelopingModule_tower (K:=K) (L:=L) (E:=E.obj) (M:=X.obj)
      letI := internalHomEnvelopingModule_comm (K:=K) (L:=L) (E:=E.obj) (M:=X.obj)
      IsInCategoryO K L H (nPos H Δ) (E.obj →ₗ[K] X.obj)) :
    Projective (finiteTensorObject H Δ E P) := by
  let A := UniversalEnvelopingAlgebra K L
  letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=E.obj) (N:=P.obj)
  letI := tensorEnvelopingModule_isScalarTower (K:=K) (L:=L) (M:=E.obj) (N:=P.obj)
  letI := tensorEnvelopingModule_smulCommClass (K:=K) (L:=L) (M:=E.obj) (N:=P.obj)
  constructor
  intro M N f q hq
  letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E.obj) (M:=M.obj)
  letI := internalHomEnvelopingModule_tower (K:=K) (L:=L) (E:=E.obj) (M:=M.obj)
  letI := internalHomEnvelopingModule_comm (K:=K) (L:=L) (E:=E.obj) (M:=M.obj)
  letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E.obj) (M:=N.obj)
  letI := internalHomEnvelopingModule_tower (K:=K) (L:=L) (E:=E.obj) (M:=N.obj)
  letI := internalHomEnvelopingModule_comm (K:=K) (L:=L) (E:=E.obj) (M:=N.obj)
  let HM : BGG.CategoryO.{u,v,max u v} K L H (nPos H Δ) :=
    ⟨ModuleCat.of A (E.obj →ₗ[K] M.obj), categoryOProperty_of_isInCategoryO H Δ (hHom M)⟩
  let HN : BGG.CategoryO.{u,v,max u v} K L H (nPos H Δ) :=
    ⟨ModuleCat.of A (E.obj →ₗ[K] N.obj), categoryOProperty_of_isInCategoryO H Δ (hHom N)⟩
  let qH : HM ⟶ HN := ObjectProperty.homMk
    (ModuleCat.ofHom (internalHomPostcompose (E:=E.obj) q.hom.hom))
  have : Epi qH := (categoryO_epi_iff_surjective H (nPos H Δ) qH).mpr
    (internalHomPostcompose_surjective q.hom.hom
      ((categoryO_epi_iff_surjective H (nPos H Δ) q).mp hq))
  let fH : P ⟶ HN := ObjectProperty.homMk (ModuleCat.ofHom (tensorHomCurry f.hom.hom))
  obtain ⟨s,hs⟩ := Projective.factors fH qH
  refine ⟨ObjectProperty.homMk (ModuleCat.ofHom (tensorHomUncurry s.hom.hom)), ?_⟩
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change q.hom.hom ((tensorHomUncurry s.hom.hom) t) = f.hom.hom t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul e p => exact congrArg (fun t : P ⟶ HN => t.hom p e) hs

/-- Finite-dimensional tensor factors preserve native projectivity in O. -/
theorem finiteTensorObject_projective
    (E P : BGG.CategoryO.{u,v,max u v} K L H (nPos H Δ)) [Module.Finite K E.obj]
    [Projective P] : Projective (finiteTensorObject H Δ E P) :=
  finiteTensorObject_projective_of_internalHom H Δ E P (fun X =>
    IsInCategoryO.internalHom_finite_weight H (nPos H Δ) E.property.2.1 X.property)
end BGG.CategoryO
attribute [instance] LinearMap.instSMul LinearMap.instDistribMulAction
attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction






