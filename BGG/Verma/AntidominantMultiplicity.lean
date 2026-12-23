import BGG.CategoryO.ProjectiveFlagBound
import BGG.CategoryO.ProjectiveEnoughVerma
import BGG.Verma.OrbitSimplicity
import BGG.Verma.BGGNecessity
import BGG.Verma.ExtremalWeights

/-! Integral antidominant composition multiplicity via an actual projective tensor module. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace BGG.Verma
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped TensorProduct ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] LinearMap.instSMul LinearMap.instDistribMulAction
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Tensoring the projective M(-rho) with the ordinary dual of L(nu)
gives the actual finite-weight bound on composition multiplicity. -/
theorem compositionMultiplicity_le_dual_tensor_weight
    (ν : H →ₗ[K] K) (hν : DominantIntegral H Δ ν) (μ : H →ₗ[K] K) :
    letI := Contragredient.envelopingModule (K:=K) (L:=L) (M:=SimpleQuotient H Δ ν)
    letI := Contragredient.tower (K:=K) (L:=L) (M:=SimpleQuotient H Δ ν)
    letI := Contragredient.comm (K:=K) (L:=L) (M:=SimpleQuotient H Δ ν)
    letI := TensorIdentity.restrictedModule (E:=Module.Dual K (SimpleQuotient H Δ ν)) (bPos H Δ).incl
    letI := TensorIdentity.restrictedTower (E:=Module.Dual K (SimpleQuotient H Δ ν)) (bPos H Δ).incl
    letI := TensorIdentity.restrictedComm (E:=Module.Dual K (SimpleQuotient H Δ ν)) (bPos H Δ).incl
    characterMultiplicity H Δ (isInCategoryO H Δ μ) (-Center.rho H Δ - ν) ≤
      (BorelFlag.cartanCharacter H Δ (Module.Dual K (SimpleQuotient H Δ ν))
        (μ + Center.rho H Δ) : ℤ) := by
  let F := SimpleQuotient H Δ ν
  letI : Module.Finite K F := simpleQuotient_finite_of_dominantIntegral H Δ ν hν
  letI := Contragredient.envelopingModule (K:=K) (L:=L) (M:=F)
  letI := Contragredient.tower (K:=K) (L:=L) (M:=F)
  letI := Contragredient.comm (K:=K) (L:=L) (M:=F)
  let A := UniversalEnvelopingAlgebra K L
  let E : BGG.CategoryO.{u,u,u} K L H (nPos H Δ) :=
    ⟨ModuleCat.of A (Module.Dual K F), CategoryO.categoryOProperty_of_isInCategoryO H Δ
      (isInCategoryO_of_finite H (nPos H Δ) (M:=Module.Dual K F))⟩
  let P := CategoryO.vermaObject H Δ (-Center.rho H Δ)
  letI : Projective P := CategoryO.verma_projective_in_categoryO H Δ _
    (fun g _ => dotAction_neg_rho H Δ g.val)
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
  let T := CategoryO.finiteTensorObject H Δ E P
  letI : Projective T := CategoryO.finiteTensorObject_projective H Δ E P
  let v := simpleGenerator H Δ ν
  have hv : HighestWeightQuotient.IsHighestWeight H (nPos H Δ) ν v := by
    refine ⟨?_, simpleGenerator_weight H Δ ν⟩
    intro x
    change UniversalEnvelopingAlgebra.ι K (x:L) •
      (maximalSubmodule H Δ ν).mkQ (generator H Δ ν) = 0
    rw [← map_smul, HighestWeightQuotient.positive_generator, map_zero]
  have hsurj := TensorVermaSurjection.exists_surjection_of_character H Δ (-Center.rho H Δ) (-ν)
    (highestWeightDualCharacterQuotient H Δ ν v hv)
    (highestWeightDualCharacterQuotient_surjective H Δ ν v hv (simpleGenerator_ne_zero H Δ ν))
  rw [← sub_eq_add_neg] at hsurj
  obtain ⟨q,hq⟩ := hsurj
  letI := T.obj.isModule
  letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=Module.Dual K F) (N:=Space H Δ (-Center.rho H Δ))
  let e := @tensorEnvelopingEquiv K L E.obj P.obj (Module.Dual K F)
    (Space H Δ (-Center.rho H Δ)) _ _ _
    _ (Module.compHom E.obj (algebraMap K A)) _
      (ModuleCat.Algebra.instIsScalarTowerCarrier (M:=E.obj))
      (ModuleCat.Algebra.instSMulCommClassCarrier (M:=E.obj))
    _ (Module.compHom P.obj (algebraMap K A)) _
      (ModuleCat.Algebra.instIsScalarTowerCarrier (M:=P.obj))
      (ModuleCat.Algebra.instSMulCommClassCarrier (M:=P.obj))
    _ _ _ _ _ _ _ _ _ _
    (LinearEquiv.refl A _) (LinearEquiv.refl A _)
  let f : T ⟶ NativeVermaExtensions.simpleObj H Δ (-Center.rho H Δ - ν) :=
    ObjectProperty.homMk (ModuleCat.ofHom
      (((maximalSubmodule H Δ (-Center.rho H Δ - ν)).mkQ.comp q).comp e.toLinearMap))
  have hf : Function.Surjective f.hom :=
    (maximalSubmodule H Δ (-Center.rho H Δ - ν)).mkQ_surjective.comp (hq.comp e.surjective)
  obtain ⟨flag, _, hflag⟩ := exists_finite_tensorVermaFiltration_with_multiplicities
    (E:=Module.Dual K F) H Δ (-Center.rho H Δ)
  have hb := Reciprocity.compositionMultiplicity_le_projective_flag H Δ T
    (flag.transport e.symm) (-Center.rho H Δ - ν) μ f hf
  rw [StandardFiltration.transport_multiplicity, hflag, sub_neg_eq_add] at hb
  exact hb

/-- A regular antidominant integral shifted weight gives a genuine dominant integral tensor factor. -/
theorem regularAntidominant_negative_shift_dominant {lam : H →ₗ[K] K}
    (hlam : Weight.RegularAntidominantIntegral H Δ lam) :
    DominantIntegral H Δ (-lam - Center.rho H Δ) := by
  intro j
  obtain ⟨n, _, hn⟩ := hlam j
  have hc : (rootSystem H).coroot j = (generatorBasis H Δ).h' j :=
    (Subtype.ext (generatorBasis_h H Δ j)).symm
  rw [hc] at hn
  refine ⟨n, ?_⟩
  simp only [LinearMap.add_apply] at hn
  simp only [LinearMap.sub_apply, LinearMap.neg_apply]
  linear_combination -hn

/-- The identity lies below every actual Weyl element in Bruhat order. -/
theorem identity_weylBruhatLE (w : (rootSystem H).weylGroup) :
    Weight.WeylBruhatLE H Δ 1 w := by
  obtain ⟨a, ha, rfl⟩ := Weight.exists_weylReduced H Δ w
  have hn : Weight.WeylReduced H Δ [] := by simp [Weight.WeylReduced]
  exact Weight.weylBruhatLE_of_reduced_sublist H Δ ha hn (List.nil_sublist a)

/-- The actual extremal-weight multiplicity makes the projective tensor bound one. -/
theorem compositionMultiplicity_extremal_le_one
    (ν : H →ₗ[K] K) (hν : DominantIntegral H Δ ν) (w : (rootSystem H).weylGroup) :
    characterMultiplicity H Δ (isInCategoryO H Δ (-(w • ν) - Center.rho H Δ))
      (-Center.rho H Δ - ν) ≤ 1 := by
  have hb := compositionMultiplicity_le_dual_tensor_weight H Δ ν hν
    (-(w • ν) - Center.rho H Δ)
  simp only [sub_add_cancel] at hb
  rw [simple_dual_borel_character_extremal H Δ ν hν w] at hb
  exact hb

/-- Regular integral case of the antidominant composition-multiplicity theorem:
the antidominant simple occurs exactly once in every actual Verma module of its orbit. -/
theorem regularAntidominant_compositionMultiplicity_eq_one {lam : H →ₗ[K] K}
    (hlam : Weight.RegularAntidominantIntegral H Δ lam) (w : (rootSystem H).weylGroup) :
    characterMultiplicity H Δ (isInCategoryO H Δ (Center.dotAction H Δ w.val lam)) lam = 1 := by
  let ν := -lam - Center.rho H Δ
  have hν : DominantIntegral H Δ ν := regularAntidominant_negative_shift_dominant H Δ hlam
  have hb := compositionMultiplicity_extremal_le_one H Δ ν hν w
  have hbot : -Center.rho H Δ - ν = lam := by dsimp [ν]; abel
  have hwt : -(w • ν) - Center.rho H Δ = Center.dotAction H Δ w.val lam := by
    have he : ν = -(lam + Center.rho H Δ) := by dsimp [ν]; abel
    change -w.val.weightEquiv ν - Center.rho H Δ =
      w.val.weightEquiv (lam + Center.rho H Δ) - Center.rho H Δ
    rw [he, map_neg, neg_neg]
  rw [hbot, hwt] at hb
  have hp := (characterMultiplicity_pos_iff_weylBruhatLE H Δ hlam 1 w).mpr
    (identity_weylBruhatLE H Δ w)
  simp only [OneMemClass.coe_one, Center.dotAction_one] at hp
  omega

end BGG.Verma
attribute [instance] LinearMap.instSMul LinearMap.instDistribMulAction
attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
