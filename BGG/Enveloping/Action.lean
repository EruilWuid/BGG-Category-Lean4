/-
Copyright (c) 2025 Kalle Kytölä. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kalle Kytölä
Adapted from VirasoroProject/LieAlgebraModuleUEA.lean.
-/
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.GroupTheory.GroupAction.Ring
namespace BGG
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k g M : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
  [AddCommGroup M] [Module k M]
@[reducible] noncomputable def envelopingModule (ρ : g →ₗ⁅k⁆ Module.End k M) :
    Module (UniversalEnvelopingAlgebra k g) M where
  smul a v := UniversalEnvelopingAlgebra.lift k ρ a v
  one_smul v := by change UniversalEnvelopingAlgebra.lift k ρ 1 v = v; simp
  mul_smul a b v := by
    change UniversalEnvelopingAlgebra.lift k ρ (a * b) v =
      UniversalEnvelopingAlgebra.lift k ρ a (UniversalEnvelopingAlgebra.lift k ρ b v)
    simp
  smul_zero a := by change UniversalEnvelopingAlgebra.lift k ρ a 0 = 0; simp
  smul_add a v w := by
    change UniversalEnvelopingAlgebra.lift k ρ a (v + w) = UniversalEnvelopingAlgebra.lift k ρ a v + UniversalEnvelopingAlgebra.lift k ρ a w; simp
  add_smul a b v := by
    change UniversalEnvelopingAlgebra.lift k ρ (a + b) v = UniversalEnvelopingAlgebra.lift k ρ a v + UniversalEnvelopingAlgebra.lift k ρ b v; simp
  zero_smul v := by change UniversalEnvelopingAlgebra.lift k ρ 0 v = 0; simp
variable (ρ : g →ₗ⁅k⁆ Module.End k M)
@[simp] theorem envelopingModule_ι_smul (x : g) (v : M) :
    (envelopingModule ρ).smul (UniversalEnvelopingAlgebra.ι k x) v = ρ x v := by
  change UniversalEnvelopingAlgebra.lift k ρ (UniversalEnvelopingAlgebra.ι k x) v = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
theorem envelopingModule_isScalarTower :
    letI := envelopingModule ρ
    IsScalarTower k (UniversalEnvelopingAlgebra k g) M := by
  let := envelopingModule ρ
  constructor
  intro r a v
  change UniversalEnvelopingAlgebra.lift k ρ (r • a) v =
    r • UniversalEnvelopingAlgebra.lift k ρ a v
  simp
theorem envelopingModule_smulCommClass :
    letI := envelopingModule ρ
    SMulCommClass k (UniversalEnvelopingAlgebra k g) M := by
  let := envelopingModule ρ
  constructor
  intro r a v
  change r • UniversalEnvelopingAlgebra.lift k ρ a v =
    UniversalEnvelopingAlgebra.lift k ρ a (r • v)
  simp
theorem enveloping_induction
    (C : UniversalEnvelopingAlgebra k g → Prop)
    (hscalar : ∀ r, C (algebraMap k (UniversalEnvelopingAlgebra k g) r))
    (hlie : ∀ x, C (UniversalEnvelopingAlgebra.ι k x))
    (hmul : ∀ a b, C a → C b → C (a * b))
    (hadd : ∀ a b, C a → C b → C (a + b)) (a : UniversalEnvelopingAlgebra k g) : C a := by
  obtain ⟨t, rfl⟩ := RingCon.mkₐ_surjective (α := k) (UniversalEnvelopingAlgebra.ringCon k g) a
  apply TensorAlgebra.induction (C := fun t => C (UniversalEnvelopingAlgebra.mkAlgHom k g t))
  · intro r
    simpa using hscalar r
  · exact hlie
  · intro a b ha hb
    simpa using hmul _ _ ha hb
  · intro a b ha hb
    simpa using hadd _ _ ha hb
variable [Module (UniversalEnvelopingAlgebra k g) M]
  [IsScalarTower k (UniversalEnvelopingAlgebra k g) M]
theorem enveloping_smul_mem (N : Submodule k M)
    (hN : ∀ (x : g) (v : M), v ∈ N → UniversalEnvelopingAlgebra.ι k x • v ∈ N)
    (a : UniversalEnvelopingAlgebra k g) (v : M) (hv : v ∈ N) : a • v ∈ N := by
  apply enveloping_induction (C := fun a => ∀ v, v ∈ N → a • v ∈ N) ?_ ?_ ?_ ?_ a v hv
  · intro r v hv
    simpa only [algebraMap_smul] using N.smul_mem r hv
  · exact hN
  · intro a b ha hb v hv
    simpa only [mul_smul] using ha _ (hb _ hv)
  · intro a b ha hb v hv
    simpa only [add_smul] using N.add_mem (ha _ hv) (hb _ hv)
end BGG


