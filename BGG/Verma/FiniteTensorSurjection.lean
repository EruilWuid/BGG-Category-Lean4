import BGG.Verma.FiniteTensorVermaFiltration
import BGG.Weight.Contragredient

/-! Actual epimorphisms from finite-factor tensor Verma modules to shifted
Verma modules, constructed by a quotient character of the finite factor. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
variable {K L E : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup E] [Module K E]
  [Module (UniversalEnvelopingAlgebra K (bPos H Δ)) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K (bPos H Δ)) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K (bPos H Δ)) K E]

def twistCharacterQuotient (lam ν : H →ₗ[K] K)
    (q : E →ₗ[UniversalEnvelopingAlgebra K (bPos H Δ)] BorelFlag.CharacterSpace H Δ ν) :
    letI := tensorEnvelopingModule (K:=K) (L:=bPos H Δ) (M:=E)
      (N:=BorelFlag.CharacterSpace H Δ lam)
    E ⊗[K] BorelFlag.CharacterSpace H Δ lam →ₗ[UniversalEnvelopingAlgebra K (bPos H Δ)]
      BorelFlag.CharacterSpace H Δ (lam+ν) := by
  letI := tensorEnvelopingModule (K:=K) (L:=bPos H Δ) (M:=E)
    (N:=BorelFlag.CharacterSpace H Δ lam)
  letI := tensorEnvelopingModule_isScalarTower (K:=K) (L:=bPos H Δ) (M:=E)
    (N:=BorelFlag.CharacterSpace H Δ lam)
  let p : E ⊗[K] BorelFlag.CharacterSpace H Δ lam →ₗ[K]
      BorelFlag.CharacterSpace H Δ (lam+ν) :=
    (TensorProduct.lid K K).toLinearMap.comp
      (TensorProduct.map (q.restrictScalars K) (LinearMap.id : K →ₗ[K] K))
  apply Induction.linearOfIota p
  intro x t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [smul_add, map_add, ha, hb]
  | tmul e r =>
    rw [tensorEnvelopingModule_iota_tmul, map_add]
    change K at r
    let qe : K := q e
    let qx : K := q (UniversalEnvelopingAlgebra.ι K x • e)
    change qx * r + qe * (CharacterQuotient.character (borelCharacter H Δ lam)
        (UniversalEnvelopingAlgebra.ι K x) * r) =
      CharacterQuotient.character (borelCharacter H Δ (lam+ν))
        (UniversalEnvelopingAlgebra.ι K x) * (qe * r)
    have hqx : qx = CharacterQuotient.character (borelCharacter H Δ ν)
        (UniversalEnvelopingAlgebra.ι K x) * qe := q.map_smul _ _
    rw [hqx, CharacterQuotient.character_iota, CharacterQuotient.character_iota,
      CharacterQuotient.character_iota]
    have hc : borelCharacter H Δ (lam+ν) x =
        borelCharacter H Δ lam x + borelCharacter H Δ ν x := rfl
    rw [hc]
    ring

theorem twistCharacterQuotient_surjective (lam ν : H →ₗ[K] K)
    (q : E →ₗ[UniversalEnvelopingAlgebra K (bPos H Δ)] BorelFlag.CharacterSpace H Δ ν)
    (hq : Function.Surjective q) :
    letI := tensorEnvelopingModule (K:=K) (L:=bPos H Δ) (M:=E)
      (N:=BorelFlag.CharacterSpace H Δ lam)
    Function.Surjective (twistCharacterQuotient H Δ lam ν q) := by
  letI := tensorEnvelopingModule (K:=K) (L:=bPos H Δ) (M:=E)
    (N:=BorelFlag.CharacterSpace H Δ lam)
  intro r
  obtain ⟨e, he⟩ := hq (1 : K)
  refine ⟨e ⊗ₜ[K] r, ?_⟩
  change K at r
  let qe : K := q e
  change qe * r = r
  have he : qe = 1 := he
  rw [he, one_mul]


section HighestWeightDual
variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]

theorem highestWeight_borel_relation (ν : H →ₗ[K] K) (v : M)
    (hv : HighestWeightQuotient.IsHighestWeight H (nPos H Δ) ν v) (x : bPos H Δ) :
    UniversalEnvelopingAlgebra.ι K (x:L) • v = borelCharacter H Δ ν x • v := by
  obtain ⟨⟨h,n⟩, rfl⟩ := (BGG.Lie.Triangular.borelEquiv (generatorBasis H Δ)).surjective x
  rw [borelCharacter, BGG.Lie.Triangular.borelCharacter_borelEquiv]
  change UniversalEnvelopingAlgebra.ι K ((h:L)+(n:L)) • v = ν h • v
  rw [map_add, add_smul, hv.2, hv.1, add_zero]

def highestWeightDualCharacterQuotient (ν : H →ₗ[K] K) (v : M)
    (hv : HighestWeightQuotient.IsHighestWeight H (nPos H Δ) ν v) :
    letI := Contragredient.envelopingModule (K:=K) (L:=L) (M:=M)
    letI := Contragredient.tower (K:=K) (L:=L) (M:=M)
    letI := Contragredient.comm (K:=K) (L:=L) (M:=M)
    letI := TensorIdentity.restrictedModule (E:=Module.Dual K M) (bPos H Δ).incl
    letI := TensorIdentity.restrictedTower (E:=Module.Dual K M) (bPos H Δ).incl
    Module.Dual K M →ₗ[UniversalEnvelopingAlgebra K (bPos H Δ)]
      BorelFlag.CharacterSpace H Δ (-ν) := by
  letI := Contragredient.envelopingModule (K:=K) (L:=L) (M:=M)
  letI := Contragredient.tower (K:=K) (L:=L) (M:=M)
  letI := Contragredient.comm (K:=K) (L:=L) (M:=M)
  letI := TensorIdentity.restrictedModule (E:=Module.Dual K M) (bPos H Δ).incl
  letI := TensorIdentity.restrictedTower (E:=Module.Dual K M) (bPos H Δ).incl
  let p : Module.Dual K M →ₗ[K] BorelFlag.CharacterSpace H Δ (-ν) :=
    Module.Dual.eval K M v
  apply Induction.linearOfIota p
  intro x φ
  change (UniversalEnvelopingAlgebra.ι K x • φ) v = _
  have hι : UniversalEnvelopingAlgebra.ι K x • φ =
      (Contragredient.envelopingModule (K:=K) (L:=L) (M:=M)).smul
        (UniversalEnvelopingAlgebra.ι K (x:L)) φ := by
    change (Contragredient.envelopingModule (K:=K) (L:=L) (M:=M)).smul
      (PBW.envelopingMap (bPos H Δ).incl (UniversalEnvelopingAlgebra.ι K x)) φ = _
    rw [PBW.envelopingMap_iota]
    rfl
  have hd : (Contragredient.envelopingModule (K:=K) (L:=L) (M:=M)).smul
      (UniversalEnvelopingAlgebra.ι K (x:L)) φ v =
      -φ (UniversalEnvelopingAlgebra.ι K (x:L) • v) :=
    Contragredient.iota_apply (K:=K) (L:=L) (M:=M) (x:L) φ v
  rw [hι, hd, highestWeight_borel_relation H Δ ν v hv, map_smul]
  change -(borelCharacter H Δ ν x * φ v) =
    CharacterQuotient.character (borelCharacter H Δ (-ν))
      (UniversalEnvelopingAlgebra.ι K x) * φ v
  rw [CharacterQuotient.character_iota]
  have hc : borelCharacter H Δ (-ν) x = -borelCharacter H Δ ν x := rfl
  rw [hc]
  ring

theorem highestWeightDualCharacterQuotient_surjective (ν : H →ₗ[K] K) (v : M)
    (hv : HighestWeightQuotient.IsHighestWeight H (nPos H Δ) ν v) (hv0 : v ≠ 0) :
    letI := Contragredient.envelopingModule (K:=K) (L:=L) (M:=M)
    letI := Contragredient.tower (K:=K) (L:=L) (M:=M)
    letI := Contragredient.comm (K:=K) (L:=L) (M:=M)
    letI := TensorIdentity.restrictedModule (E:=Module.Dual K M) (bPos H Δ).incl
    letI := TensorIdentity.restrictedTower (E:=Module.Dual K M) (bPos H Δ).incl
    Function.Surjective (highestWeightDualCharacterQuotient H Δ ν v hv) := by
  letI := Contragredient.envelopingModule (K:=K) (L:=L) (M:=M)
  letI := Contragredient.tower (K:=K) (L:=L) (M:=M)
  letI := Contragredient.comm (K:=K) (L:=L) (M:=M)
  letI := TensorIdentity.restrictedModule (E:=Module.Dual K M) (bPos H Δ).incl
  letI := TensorIdentity.restrictedTower (E:=Module.Dual K M) (bPos H Δ).incl
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hv0
  intro r
  change K at r
  refine ⟨r • φ, ?_⟩
  change r * φ v = r
  rw [hφ, mul_one]

end HighestWeightDual
end BGG.Verma

namespace BGG.TensorVermaSurjection
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L E : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]

/-- An actual quotient character of the restricted tensor factor induces an
actual epimorphism of tensor Verma modules. No filtration or projectivity is assumed. -/
theorem exists_surjection_of_character (lam ν : H →ₗ[K] K)
    (q :
      letI := TensorIdentity.restrictedModule (E:=E) (bPos H Δ).incl
      letI := TensorIdentity.restrictedTower (E:=E) (bPos H Δ).incl
      E →ₗ[UniversalEnvelopingAlgebra K (bPos H Δ)] BorelFlag.CharacterSpace H Δ ν)
    (hq :
      letI := TensorIdentity.restrictedModule (E:=E) (bPos H Δ).incl
      letI := TensorIdentity.restrictedTower (E:=E) (bPos H Δ).incl
      Function.Surjective q) :
    letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=E) (N:=Verma.Space H Δ lam)
    ∃ p : E ⊗[K] Verma.Space H Δ lam →ₗ[UniversalEnvelopingAlgebra K L]
      Verma.Space H Δ (lam+ν), Function.Surjective p := by
  letI := TensorIdentity.restrictedModule (E:=E) (bPos H Δ).incl
  letI := TensorIdentity.restrictedTower (E:=E) (bPos H Δ).incl
  letI := TensorIdentity.restrictedComm (E:=E) (bPos H Δ).incl
  letI := tensorEnvelopingModule (K:=K) (L:=bPos H Δ) (M:=E)
    (N:=BorelFlag.CharacterSpace H Δ lam)
  letI := tensorEnvelopingModule_isScalarTower (K:=K) (L:=bPos H Δ) (M:=E)
    (N:=BorelFlag.CharacterSpace H Δ lam)
  letI := tensorEnvelopingModule_smulCommClass (K:=K) (L:=bPos H Δ) (M:=E)
    (N:=BorelFlag.CharacterSpace H Δ lam)
  letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=E) (N:=Verma.Space H Δ lam)
  let e := (TensorIdentity.equivOfEnveloping (E:=E)
    (V:=BorelFlag.CharacterSpace H Δ lam) (bPos H Δ).incl).trans
      (tensorEnvelopingEquiv (LinearEquiv.refl (UniversalEnvelopingAlgebra K L) E)
        (Verma.inducedCharacterEquiv H Δ lam))
  let qt := Verma.twistCharacterQuotient H Δ lam ν q
  let p := (Verma.inducedCharacterEquiv H Δ (lam+ν)).toLinearMap.comp
    ((Induction.map (PBW.envelopingMap (bPos H Δ).incl) qt).comp e.symm.toLinearMap)
  refine ⟨p, ?_⟩
  exact (Verma.inducedCharacterEquiv H Δ (lam+ν)).surjective.comp
    ((Induction.map_surjective (PBW.envelopingMap (bPos H Δ).incl) qt
      (Verma.twistCharacterQuotient_surjective H Δ lam ν q hq)).comp e.symm.surjective)

end BGG.TensorVermaSurjection
attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction



