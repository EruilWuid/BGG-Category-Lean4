import BGG.Verma.TensorIdentity

noncomputable section
namespace BGG
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [mU : Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

/-- Extending a restricted enveloping action returns the original module structure. -/
theorem envelopingModule_roundtrip_tensor :
    letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
    letI := lieModuleOfEnveloping (k := K) (g := L) (M := M)
    envelopingModule (LieModule.toEnd K L M) = mU := by
  letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  letI := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  have he : UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L M) = Algebra.lsmul K K M := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext x m
    change UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L M)
      (UniversalEnvelopingAlgebra.ι K x) m = UniversalEnvelopingAlgebra.ι K x • m
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  apply Module.ext'
  intro a m
  change UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L M) a m = a • m
  rw [he]
  rfl

namespace TensorIdentity
variable {B E V : Type*} [LieRing B] [LieAlgebra K B]
  [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]
  [AddCommGroup V] [Module K V] [Module (UniversalEnvelopingAlgebra K B) V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K B) V]
  [SMulCommClass (UniversalEnvelopingAlgebra K B) K V]
local notation "UL" => UniversalEnvelopingAlgebra K L
local notation "UB" => UniversalEnvelopingAlgebra K B
variable (g : B →ₗ⁅K⁆ L)

/-- Actual restriction of the given U(L)-action along U(g). -/
@[reducible] def restrictedModule : Module UB E :=
  Module.compHom E (PBW.envelopingMap g).toRingHom

theorem restrictedTower :
    letI := restrictedModule (E := E) g
    IsScalarTower K UB E := by
  letI := restrictedModule (E := E) g
  constructor
  intro r a e
  change PBW.envelopingMap g (r • a) • e = r • (PBW.envelopingMap g a • e)
  rw [map_smul, smul_assoc]

theorem restrictedComm :
    letI := restrictedModule (E := E) g
    SMulCommClass UB K E := by
  letI := restrictedModule (E := E) g
  constructor
  intro a r e
  change PBW.envelopingMap g a • (r • e) = r • (PBW.envelopingMap g a • e)
  exact smul_comm _ _ _

attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction in
private def equivOfEnvelopingWithGenerator :
    letI := restrictedModule (E := E) g
    letI := restrictedTower (E := E) g
    letI := restrictedComm (E := E) g
    letI := tensorEnvelopingModule (K := K) (L := B) (M := E) (N := V)
    letI := tensorEnvelopingModule (K := K) (L := L) (M := E)
      (N := Induction.Space (V := V) (PBW.envelopingMap g))
    { e : Induction.Space (V := E ⊗[K] V) (PBW.envelopingMap g) ≃ₗ[UL]
      E ⊗[K] Induction.Space (V := V) (PBW.envelopingMap g) //
      ∀ x : E, ∀ v : V, e (Induction.tensor (PBW.envelopingMap g) 1 (x ⊗ₜ[K] v)) =
        x ⊗ₜ[K] Induction.tensor (PBW.envelopingMap g) 1 v } := by
  letI := restrictedModule (E := E) g
  letI := restrictedTower (E := E) g
  letI := restrictedComm (E := E) g
  letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := E)
  letI := lieModuleOfEnveloping (k := K) (g := L) (M := E)
  letI := lieRingModuleOfEnveloping (k := K) (g := B) (M := E)
  letI := lieModuleOfEnveloping (k := K) (g := B) (M := E)
  letI := lieRingModuleOfEnveloping (k := K) (g := B) (M := V)
  letI := lieModuleOfEnveloping (k := K) (g := B) (M := V)
  have hc : ∀ (x : B) (e : E), ⁅x,e⁆ = ⁅g x,e⁆ := by
    intro x e
    change PBW.envelopingMap g (UniversalEnvelopingAlgebra.ι K x) • e =
      UniversalEnvelopingAlgebra.ι K (g x) • e
    rw [PBW.envelopingMap_iota]
  have hv := envelopingModule_roundtrip_tensor (K := K) (L := B) (M := V)
  letI := tensorEnvelopingModule (K := K) (L := B) (M := E) (N := V)
  let T (m : Module UB V) :=
    letI := m
    letI := tensorEnvelopingModule (K := K) (L := L) (M := E)
      (N := Induction.Space (V := V) (PBW.envelopingMap g))
    { e : Induction.Space (V := E ⊗[K] V) (PBW.envelopingMap g) ≃ₗ[UL]
      E ⊗[K] Induction.Space (V := V) (PBW.envelopingMap g) //
      ∀ x : E, ∀ v : V, e (Induction.tensor (PBW.envelopingMap g) 1 (x ⊗ₜ[K] v)) =
        x ⊗ₜ[K] Induction.tensor (PBW.envelopingMap g) 1 v }
  have e : T (envelopingModule (LieModule.toEnd K B V)) :=
    ⟨equiv (E := E) (V := V) g hc, equiv_generator g hc⟩
  have e' : T (inferInstance : Module UB V) := hv ▸ e
  exact e'

attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction in
/-- Tensor induction for pre-existing enveloping modules, using their actual actions. -/
def equivOfEnveloping :
    letI := restrictedModule (E := E) g
    letI := restrictedTower (E := E) g
    letI := restrictedComm (E := E) g
    letI := tensorEnvelopingModule (K := K) (L := B) (M := E) (N := V)
    letI := tensorEnvelopingModule (K := K) (L := L) (M := E)
      (N := Induction.Space (V := V) (PBW.envelopingMap g))
    Induction.Space (V := E ⊗[K] V) (PBW.envelopingMap g) ≃ₗ[UL]
      E ⊗[K] Induction.Space (V := V) (PBW.envelopingMap g) :=
  (equivOfEnvelopingWithGenerator (E := E) (V := V) g).val

attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction in
/-- The comparison sends a pure inducing tensor to the tensor of the ordinary vector
with the inducing vector in the induced module. -/
theorem equivOfEnveloping_generator :
    letI := restrictedModule (E := E) g
    letI := restrictedTower (E := E) g
    letI := restrictedComm (E := E) g
    letI := tensorEnvelopingModule (K := K) (L := B) (M := E) (N := V)
    ∀ (x : E) (v : V),
      equivOfEnveloping g (Induction.tensor (PBW.envelopingMap g) 1 (x ⊗ₜ[K] v)) =
        x ⊗ₜ[K] Induction.tensor (PBW.envelopingMap g) 1 v :=
  (equivOfEnvelopingWithGenerator (E := E) (V := V) g).property
end TensorIdentity
end BGG






