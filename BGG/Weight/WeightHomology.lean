import BGG.CategoryO.WeightExact
import BGG.CategoryO.WeightSubmodule
import Mathlib.LinearAlgebra.Isomorphisms

/-! The weight space of ordinary cohomology is the cohomology of the matching weight complex. -/

noncomputable section

namespace BGG.WeightHomology

open scoped Classical

variable {K H A B C : Type*} [Field K] [LieRing H] [LieAlgebra K H] [LieRing.IsNilpotent H]
  [AddCommGroup A] [Module K A] [LieRingModule H A] [LieModule K H A]
  [AddCommGroup B] [Module K B] [LieRingModule H B] [LieModule K H B]
  [AddCommGroup C] [Module K C] [LieRingModule H C] [LieModule K H C]
  (f : A →ₗ⁅K,H⁆ B) (g : B →ₗ⁅K,H⁆ C) (h : g.comp f = 0)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The incoming map lands in the Lie submodule of cycles. -/
def intoCycles : A →ₗ⁅K,H⁆ g.ker where
  toLinearMap := f.toLinearMap.codRestrict g.ker.toSubmodule (fun a => by
    change g (f a) = 0
    exact DFunLike.congr_fun h a)
  map_lie' := by
    intro x a
    apply Subtype.ext
    exact f.map_lie x a

/-- Boundaries as a Lie submodule of the cycle space. -/
abbrev boundaries := (intoCycles f g h).range

/-- The inherited Lie module structure on the usual homology quotient. -/
abbrev homology := g.ker ⧸ boundaries f g h

/-- The quotient morphism on a fixed ordinary cycle weight. -/
def weightClassMap (χ : H →ₗ[K] K) :
    LieModule.weightSpace g.ker χ →ₗ[K] LieModule.weightSpace (homology f g h) χ :=
  weightSpaceMap (LieSubmodule.Quotient.mk' (boundaries f g h)) χ

/-- The kernel of the quotient on a weight space consists exactly of boundaries of that weight. -/
theorem weightClassMap_ker (hA : WeightSemisimple K H A) (χ : H →ₗ[K] K) :
    (weightClassMap f g h χ).ker = (weightSpaceMap (intoCycles f g h) χ).range := by
  let e := intoCycles f g h
  let R := boundaries f g h
  let r : A →ₗ⁅K,H⁆ R := {
    toLinearMap := e.toLinearMap.codRestrict R.toSubmodule (fun a =>
      (LieModuleHom.mem_range e (e a)).mpr ⟨a,rfl⟩)
    map_lie' := by
      intro x a
      apply Subtype.ext
      exact e.map_lie x a }
  have hr : Function.Surjective r := by
    intro z
    obtain ⟨a,ha⟩ := (LieModuleHom.mem_range e z.val).mp z.property
    exact ⟨a,Subtype.ext ha⟩
  ext z
  constructor
  · intro hz
    have hq : LieSubmodule.Quotient.mk' R z.val = 0 :=
      congrArg Subtype.val ((LinearMap.mem_ker).mp hz)
    have hzR := (LieSubmodule.Quotient.mk_eq_zero R).mp hq
    let u : R := ⟨z.val,hzR⟩
    have hu : u ∈ LieModule.weightSpace R χ := by
      rw [LieModule.mem_weightSpace]
      intro x
      apply Subtype.ext
      exact (LieModule.mem_weightSpace χ z.val).mp z.property x
    obtain ⟨a,ha,he⟩ := exists_weight_preimage hA r hr χ hu
    exact ⟨⟨a,ha⟩,Subtype.ext (congrArg (fun x : R => x.val) he)⟩
  · rintro ⟨a,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact (LieSubmodule.Quotient.mk_eq_zero R).mpr
      ((LieModuleHom.mem_range e (e a.val)).mpr ⟨a.val,rfl⟩)

/-- Quotienting a single cycle weight by its incoming boundaries yields the weight space of homology. -/
def weightHomologyEquiv (hA : WeightSemisimple K H A) (hB : WeightSemisimple K H B)
    (χ : H →ₗ[K] K) :
    (LieModule.weightSpace g.ker χ ⧸ (weightSpaceMap (intoCycles f g h) χ).range) ≃ₗ[K]
      LieModule.weightSpace (homology f g h) χ := by
  let q := weightClassMap f g h χ
  have hZ : WeightSemisimple K H g.ker := hB.submodule g.ker
  have hs : Function.Surjective q := weightSpaceMap_surjective hZ
    (LieSubmodule.Quotient.mk' (boundaries f g h))
    (LieSubmodule.Quotient.surjective_mk' (boundaries f g h)) χ
  exact (Submodule.quotEquivOfEq _ _ (weightClassMap_ker f g h hA χ).symm).trans
    (LinearMap.quotKerEquivOfSurjective q hs)

end BGG.WeightHomology