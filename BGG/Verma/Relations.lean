/-
Copyright (c) 2025 Kalle Kytölä. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kalle Kytölä
Adapted from VirasoroProject/VermaModule.lean.
-/
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Basic
namespace BGG
variable {k A ι : Type*} [CommRing k] [Ring A] [Algebra k A]
def relationIdeal (η : ι → A × k) : Submodule A A :=
  Submodule.span A (Set.range fun i => (η i).1 - algebraMap k A (η i).2)
abbrev RelationQuotient (η : ι → A × k) := A ⧸ relationIdeal η
namespace RelationQuotient
variable (η : ι → A × k)
def generator : RelationQuotient η := Submodule.Quotient.mk 1
theorem exists_smul_generator (v : RelationQuotient η) : ∃ a : A, a • generator η = v := by
  obtain ⟨a, rfl⟩ := (relationIdeal η).mkQ_surjective v
  exact ⟨a, by simp [generator, ← Submodule.Quotient.mk_smul]⟩
theorem generator_cyclic : Submodule.span A {generator η} = ⊤ :=
  (Submodule.span_singleton_eq_top_iff A _).mpr (exists_smul_generator η)
theorem relation_algebraMap (i : ι) :
    (η i).1 • generator η = algebraMap k A (η i).2 • generator η := by
  change (Submodule.Quotient.mk ((η i).1 • (1 : A)) : RelationQuotient η) =
    Submodule.Quotient.mk ((algebraMap k A (η i).2) • 1)
  rw [Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨i, by simp⟩
theorem relation (i : ι) : (η i).1 • generator η = (η i).2 • generator η := by
  simpa only [algebraMap_smul] using relation_algebraMap η i
variable {M : Type*} [AddCommGroup M] [Module A M]
def smulVector (v : M) : A →ₗ[A] M where
  toFun a := a • v
  map_add' a b := add_smul a b v
  map_smul' a b := mul_smul a b v
theorem relationIdeal_le_ker {v : M}
    (hv : ∀ i, (η i).1 • v = algebraMap k A (η i).2 • v) :
    relationIdeal η ≤ LinearMap.ker (smulVector v) := by
  apply Submodule.span_le.mpr
  rintro a ⟨i, rfl⟩
  change ((η i).1 - algebraMap k A (η i).2) • v = 0
  rw [sub_smul, hv i, sub_self]
def universalMap {v : M}
    (hv : ∀ i, (η i).1 • v = algebraMap k A (η i).2 • v) :
    RelationQuotient η →ₗ[A] M :=
  (relationIdeal η).liftQ (smulVector v) (relationIdeal_le_ker η hv)
@[simp] theorem universalMap_generator {v : M}
    (hv : ∀ i, (η i).1 • v = algebraMap k A (η i).2 • v) :
    universalMap η hv (generator η) = v := by
  change (1 : A) • v = v
  exact one_smul A v
@[ext] theorem hom_ext {f g : RelationQuotient η →ₗ[A] M}
    (h : f (generator η) = g (generator η)) : f = g := by
  apply LinearMap.ext
  intro v
  obtain ⟨a, rfl⟩ := exists_smul_generator η v
  simp only [map_smul, h]
theorem existsUnique_map (v : M)
    (hv : ∀ i, (η i).1 • v = algebraMap k A (η i).2 • v) :
    ∃! f : RelationQuotient η →ₗ[A] M, f (generator η) = v := by
  refine ⟨universalMap η hv, universalMap_generator η hv, ?_⟩
  intro f hf
  exact hom_ext η (hf.trans (universalMap_generator η hv).symm)
theorem range_universalMap {v : M}
    (hv : ∀ i, (η i).1 • v = algebraMap k A (η i).2 • v) :
    LinearMap.range (universalMap η hv) = Submodule.span A {v} := by
  have h := generator_cyclic η ▸ Submodule.map_top (universalMap η hv)
  simpa [Submodule.map_span] using h.symm

variable [Module k M] [IsScalarTower k A M]
def universalMapOfScalar {v : M} (hv : ∀ i, (η i).1 • v = (η i).2 • v) :
    RelationQuotient η →ₗ[A] M :=
  universalMap η (by simpa only [algebraMap_smul] using hv)
@[simp] theorem universalMapOfScalar_generator {v : M}
    (hv : ∀ i, (η i).1 • v = (η i).2 • v) :
    universalMapOfScalar η hv (generator η) = v := by
  exact universalMap_generator η (by simpa only [algebraMap_smul] using hv)

def universalLinearMap {v : M} (hv : ∀ i, (η i).1 • v = (η i).2 • v) :
    RelationQuotient η →ₗ[k] M := (universalMapOfScalar η hv).restrictScalars k
@[simp] theorem universalLinearMap_generator {v : M}
    (hv : ∀ i, (η i).1 • v = (η i).2 • v) :
    universalLinearMap η hv (generator η) = v := by
  exact universalMap_generator η (by simpa only [algebraMap_smul] using hv)
end RelationQuotient
end BGG
