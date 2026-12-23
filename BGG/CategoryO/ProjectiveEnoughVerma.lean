import BGG.CategoryO.ProjectiveGlobal
import BGG.CategoryO.ProjectiveTensorCategory
import BGG.CategoryO.FiniteRepresentation
import BGG.Center.DominantShift
import BGG.Verma.FiniteTensorSurjection
import BGG.Verma.IntegrableWeights
import BGG.Verma.FiniteTensorMultiplicity

noncomputable section
namespace BGG.CategoryO
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped TensorProduct ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] LinearMap.instSMul LinearMap.instDistribMulAction
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
universe u v
variable {K : Type u} {L : Type v} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Every Verma module is a quotient of an actual finite-dimensional tensor
factor times a projective dominant Verma, hence has a native projective presentation. -/
theorem verma_projectivePresentation_with_filtration (lam : H →ₗ[K] K) :
    ∃ p : ProjectivePresentation (vermaObject H Δ lam),
      Nonempty (StandardFiltration (A:=UniversalEnvelopingAlgebra K L) (Verma.Space H Δ) p.p.obj) := by
  obtain ⟨n,hn⟩ := Center.exists_dot_maximal_shift H Δ lam
  let ν := n • Center.rho H Δ
  have hν : DominantIntegral H Δ ν := Center.nsmul_rho_dominantIntegral H Δ n
  let F := Verma.SimpleQuotient H Δ ν
  letI : Module.Finite K F := Verma.simpleQuotient_finite_of_dominantIntegral H Δ ν hν
  letI := Contragredient.envelopingModule (K:=K) (L:=L) (M:=F)
  letI := Contragredient.tower (K:=K) (L:=L) (M:=F)
  letI := Contragredient.comm (K:=K) (L:=L) (M:=F)
  let A := UniversalEnvelopingAlgebra K L
  let E : BGG.CategoryO.{u,v,max u v} K L H (nPos H Δ) :=
    ⟨ModuleCat.of A (Module.Dual K F), categoryOProperty_of_isInCategoryO H Δ
      (isInCategoryO_of_finite H (nPos H Δ) (M:=Module.Dual K F))⟩
  let P := vermaObject H Δ (lam+ν)
  have hP : Projective P := by
    apply verma_projective_in_categoryO H Δ
    intro g hg
    have hmem : g.val ∈ Center.simpleReflectionGroup H Δ := by
      rw [Center.simpleReflectionGroup_eq_weylGroup]
      exact g.property
    exact (hn ⟨g.val,hmem⟩ hg).symm
  letI : Projective P := hP
  have hfin : letI := Module.compHom (Module.Dual K F) (algebraMap K A)
      Module.Finite K (Module.Dual K F) := by
    have he : Module.compHom (Module.Dual K F) (algebraMap K A) =
        (inferInstance : Module K (Module.Dual K F)) := by
      apply Module.ext'
      intro r m
      exact IsScalarTower.algebraMap_smul A r m
    rw [he]
    infer_instance
  letI := hfin
  let Q := finiteTensorObject H Δ E P
  letI : Projective Q := finiteTensorObject_projective H Δ E P
  let v := Verma.simpleGenerator H Δ ν
  have hv : HighestWeightQuotient.IsHighestWeight H (nPos H Δ) ν v := by
    refine ⟨?_, Verma.simpleGenerator_weight H Δ ν⟩
    intro x
    change UniversalEnvelopingAlgebra.ι K (x:L) •
      (Verma.maximalSubmodule H Δ ν).mkQ (Verma.generator H Δ ν) = 0
    rw [← map_smul, HighestWeightQuotient.positive_generator, map_zero]
  have hsurj := TensorVermaSurjection.exists_surjection_of_character H Δ (lam+ν) (-ν)
    (Verma.highestWeightDualCharacterQuotient H Δ ν v hv)
    (Verma.highestWeightDualCharacterQuotient_surjective H Δ ν v hv
      (Verma.simpleGenerator_ne_zero H Δ ν))
  have he : lam + ν + -ν = lam := add_neg_cancel_right _ _
  rw [he] at hsurj
  obtain ⟨q,hq⟩ := hsurj
  letI := Q.obj.isModule
  letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=Module.Dual K F) (N:=Verma.Space H Δ (lam+ν))
  let e := @tensorEnvelopingEquiv K L E.obj P.obj (Module.Dual K F)
    (Verma.Space H Δ (lam+ν)) _ _ _
    _ (Module.compHom E.obj (algebraMap K A)) _
      (ModuleCat.Algebra.instIsScalarTowerCarrier (M:=E.obj))
      (ModuleCat.Algebra.instSMulCommClassCarrier (M:=E.obj))
    _ (Module.compHom P.obj (algebraMap K A)) _
      (ModuleCat.Algebra.instIsScalarTowerCarrier (M:=P.obj))
      (ModuleCat.Algebra.instSMulCommClassCarrier (M:=P.obj))
    _ _ _ _ _ _ _ _ _ _
    (LinearEquiv.refl A _) (LinearEquiv.refl A _)
  let f : Q ⟶ vermaObject H Δ lam :=
    ObjectProperty.homMk (ModuleCat.ofHom (q.comp e.toLinearMap))
  have : Epi f := (categoryO_epi_iff_surjective H (nPos H Δ) f).mpr (hq.comp e.surjective)
  obtain ⟨flag, _, _⟩ := Verma.exists_finite_tensorVermaFiltration_with_multiplicities
    (E:=Module.Dual K F) H Δ (lam+ν)
  exact ⟨⟨Q,f⟩, ⟨flag.transport e.symm⟩⟩

/-- Every Verma module admits an actual native projective presentation. -/
theorem verma_projectivePresentation (lam : H →ₗ[K] K) :
    Nonempty (ProjectivePresentation (vermaObject H Δ lam)) := by
  obtain ⟨p,_⟩ := verma_projectivePresentation_with_filtration H Δ lam
  exact ⟨p⟩

/-- The native simple highest-weight object. -/
@[reducible] def simpleObject (lam : H →ₗ[K] K) : BGG.CategoryO.{u,v,max u v} K L H (nPos H Δ) :=
  ⟨ModuleCat.of (UniversalEnvelopingAlgebra K L) (Verma.SimpleQuotient H Δ lam),
    (simple_centralBlockProperty H Δ lam).1⟩

/-- Every simple head has a projective presentation whose source has a genuine Verma flag. -/
theorem simple_projectivePresentation_with_filtration (lam : H →ₗ[K] K) :
    ∃ p : ProjectivePresentation (simpleObject H Δ lam),
      Nonempty (StandardFiltration (A:=UniversalEnvelopingAlgebra K L) (Verma.Space H Δ) p.p.obj) := by
  obtain ⟨p,hp⟩ := verma_projectivePresentation_with_filtration H Δ lam
  let q : vermaObject H Δ lam ⟶ simpleObject H Δ lam :=
    ObjectProperty.homMk (ModuleCat.ofHom (Verma.maximalSubmodule H Δ lam).mkQ)
  have : Epi q := (categoryO_epi_iff_surjective H (nPos H Δ) q).mpr
    (Verma.maximalSubmodule H Δ lam).mkQ_surjective
  exact ⟨⟨p.p,p.f ≫ q⟩,hp⟩
end BGG.CategoryO
attribute [instance] LinearMap.instSMul LinearMap.instDistribMulAction
attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction









