import BGG.Verma.WeakBGGRelativeProjection
import BGG.Verma.FiniteTensorSurjection
import BGG.CategoryO.RestrictedDualClosure
import BGG.CategoryO.TensorFinite
import BGG.Weight.FiniteBasis

noncomputable section
namespace BGG.Verma.WeakBGGTermCategoryO
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] WeakBGGTerms.borelModule WeakBGGTerms.borelTower WeakBGGTerms.borelComm
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

set_option maxHeartbeats 650000 in
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction in
theorem term_mem (n : ℕ) : IsInCategoryO K L H (nPos H Δ) (WeakBGGTerms.Term H Δ n) := by
  classical
  let E := ⋀[K]^n L
  let V := BorelFlag.CharacterSpace H Δ 0
  let ρ := LieModule.toEnd K L E
  letI := envelopingModule ρ
  letI := envelopingModule_isScalarTower ρ
  letI := (envelopingModule_smulCommClass ρ).symm
  obtain ⟨b, χ, hb⟩ := WeightSemisimple.exists_fin_weightBasis (adjoint_weightSemisimple H)
  have hbase (s : Set.powersetCard (Fin (finrank K L)) n) (h : H) :
      ρ (h : L) (b.exteriorPower n s) =
        (∑ i : Fin n, χ (Set.powersetCard.ofFinEmbEquiv.symm s i)) h • b.exteriorPower n s := by
    simpa only [LinearMap.sum_apply, ρ, E, LieModule.toEnd_apply_apply] using ExteriorPowerAction.lie_exteriorBasis b n (h : L)
      (fun i => χ i h) (fun i => hb i h) s
  have hw : (letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=E)
             letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=E)
             WeightSemisimple K H E) := by
    letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=E)
    letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=E)
    apply weightSemisimple_of_basis (M := E) (b.exteriorPower n)
      (fun s => ∑ i : Fin n, χ (Set.powersetCard.ofFinEmbEquiv.symm s i))
    intro s h
    exact (envelopingModule_ι_smul ρ (h : L) (b.exteriorPower n s)).trans (hbase s h)
  letI := TensorIdentity.restrictedModule (E:=E) (bPos H Δ).incl
  letI := TensorIdentity.restrictedTower (E:=E) (bPos H Δ).incl
  letI := TensorIdentity.restrictedComm (E:=E) (bPos H Δ).incl
  letI := tensorEnvelopingModule (K:=K) (L:=bPos H Δ) (M:=E) (N:=V)
  letI := tensorEnvelopingModule_isScalarTower (K:=K) (L:=bPos H Δ) (M:=E) (N:=V)
  letI := tensorEnvelopingModule_smulCommClass (K:=K) (L:=bPos H Δ) (M:=E) (N:=V)
  let p : E ⊗[K] V →ₗ[K] WeakBGGTerms.Fiber H Δ n :=
    (WeakBGGRelativeProjection.exteriorQuotient H Δ n).comp (TensorProduct.rid K E).toLinearMap
  let q : E ⊗[K] V →ₗ[UniversalEnvelopingAlgebra K (bPos H Δ)] WeakBGGTerms.Fiber H Δ n :=
    Induction.linearOfIota p (by
      intro x t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [smul_add, map_add, ha, hb]
      | tmul e r =>
        have ht := tensorEnvelopingModule_iota_tmul (K := K) (L := bPos H Δ) (M := E) (N := V) x e r
        rw [ht, map_add]; change K at r
        change (WeakBGGRelativeProjection.exteriorQuotient H Δ n)
          ((r : K) • (envelopingModule (LieModule.toEnd K L E)).smul
            (PBW.envelopingMap (bPos H Δ).incl (UniversalEnvelopingAlgebra.ι K x)) e) +
          (WeakBGGRelativeProjection.exteriorQuotient H Δ n)
            ((CharacterQuotient.character (borelCharacter H Δ 0) (UniversalEnvelopingAlgebra.ι K x) * r) • e) =
          (envelopingModule (LieModule.toEnd K (bPos H Δ) (WeakBGGTerms.Fiber H Δ n))).smul _
            ((WeakBGGRelativeProjection.exteriorQuotient H Δ n) ((r : K) • e))
        rw [PBW.envelopingMap_iota, envelopingModule_ι_smul, envelopingModule_ι_smul,
          CharacterQuotient.character_iota]
        change _ + (WeakBGGRelativeProjection.exteriorQuotient H Δ n) (((0 : K) * r) • e) = _
        rw [zero_mul, zero_smul, map_zero, add_zero, map_smul, map_smul]
        exact (congrArg (fun v => (r : K) • v) (WeakBGGRelativeProjection.exteriorQuotient_lie H Δ n x e)).trans (LieModule.lie_smul r x _).symm)
  have hq : Function.Surjective q := by
    intro v
    obtain ⟨w, hw'⟩ := exteriorPower.map_surjective (n := n) ((bPos H Δ).toSubmodule.mkQ_surjective) v
    refine ⟨w ⊗ₜ[K] (1 : K), ?_⟩
    change WeakBGGRelativeProjection.exteriorQuotient H Δ n ((1 : K) • w) = v
    rwa [one_smul]
  letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=E) (N:=Space H Δ 0)
  letI := tensorEnvelopingModule_isScalarTower (K:=K) (L:=L) (M:=E) (N:=Space H Δ 0)
  letI := tensorEnvelopingModule_smulCommClass (K:=K) (L:=L) (M:=E) (N:=Space H Δ 0)
  let e := (TensorIdentity.equivOfEnveloping (E:=E) (V:=V) (bPos H Δ).incl).trans
    (tensorEnvelopingEquiv (LinearEquiv.refl (UniversalEnvelopingAlgebra K L) E)
      (inducedCharacterEquiv H Δ 0))
  exact (IsInCategoryO.tensor_finite_weight H (nPos H Δ) hw (isInCategoryO H Δ 0)).of_surjective
    ((Induction.map (PBW.envelopingMap (bPos H Δ).incl) q).comp e.symm.toLinearMap)
    ((Induction.map_surjective _ q hq).comp e.symm.surjective)

end BGG.Verma.WeakBGGTermCategoryO
