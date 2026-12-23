import BGG.Enveloping.Submodules
import Mathlib.Algebra.Lie.TensorProduct

noncomputable section
namespace BGG
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

 theorem lieRingModule_eq_of_bracket {L V : Type*} [LieRing L] [AddCommGroup V]
    (a b : LieRingModule L V)
    (h : ∀ x v, @Bracket.bracket L V a.toBracket x v = @Bracket.bracket L V b.toBracket x v) : a=b := by
  cases a with
  | @mk a ha ha' ha'' =>
    cases b with
    | @mk b hb hb' hb'' =>
      have he : a=b := by
        cases a
        cases b
        congr
        funext x v
        exact h x v
      cases he
      rfl

section Recovery
variable {K L V : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [a : LieRingModule L V] [LieModule K L V]

/-- Extension to U(g), followed by restriction, recovers the original Lie action. -/
theorem envelopingModule_toEnd_restrict :
    letI := envelopingModule (LieModule.toEnd K L V)
    letI := envelopingModule_isScalarTower (LieModule.toEnd K L V)
    letI := (envelopingModule_smulCommClass (LieModule.toEnd K L V)).symm
    lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=V) = a := by
  apply lieRingModule_eq_of_bracket
  intro x v
  exact envelopingModule_ι_smul (LieModule.toEnd K L V) x v
end Recovery

variable {K L M N : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]

/-- The diagonal enveloping action on the tensor product of two enveloping modules. -/
@[reducible] def tensorEnvelopingModule : Module (UniversalEnvelopingAlgebra K L) (M ⊗[K] N) :=
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=N)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=N)
  envelopingModule (LieModule.toEnd K L (M ⊗[K] N))

attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction in
theorem tensorEnvelopingModule_isScalarTower :
    letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=M) (N:=N)
    IsScalarTower K (UniversalEnvelopingAlgebra K L) (M ⊗[K] N) := by
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=N)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=N)
  exact envelopingModule_isScalarTower (LieModule.toEnd K L (M ⊗[K] N))

attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction in
theorem tensorEnvelopingModule_smulCommClass :
    letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=M) (N:=N)
    SMulCommClass (UniversalEnvelopingAlgebra K L) K (M ⊗[K] N) := by
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=N)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=N)
  letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=M) (N:=N)
  exact (envelopingModule_smulCommClass (LieModule.toEnd K L (M ⊗[K] N))).symm

attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction in
theorem tensorEnvelopingModule_iota_tmul (x : L) (m : M) (n : N) :
    letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=M) (N:=N)
    UniversalEnvelopingAlgebra.ι K x • (m ⊗ₜ[K] n) =
      (UniversalEnvelopingAlgebra.ι K x • m) ⊗ₜ[K] n + m ⊗ₜ[K] (UniversalEnvelopingAlgebra.ι K x • n) := by
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=N)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=N)
  exact (envelopingModule_ι_smul (LieModule.toEnd K L (M ⊗[K] N)) x (m ⊗ₜ[K] n)).trans (TensorProduct.LieModule.lie_tmul_right x m n)
end BGG





