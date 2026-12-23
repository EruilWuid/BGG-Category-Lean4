import BGG.Weight.WeylHomogeneousFreeBasis
import BGG.Center.QuadraticSlope
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-! In the semisimple case there are no invariant linear forms.
The sum of the squares of all coroot lines is an explicit quadratic
invariant, nonzero whenever there is a root. -/
noncomputable section

namespace BGG.Center.WeylReflectionPolynomial.Chevalley

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight
open scoped Classical

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "R" => ordinaryInvariants H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "D" => weylDividedDifference H Δ
local notation "S" => homogeneousSchubertPolynomial H Δ
local notation "len" => weylLength H Δ

attribute [local instance] finiteWeyl fintypeWeyl
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

local notation "Φ" => rootSystem H
local notation "g" => cartanPolynomialGenerator H Δ

theorem linear_form {p : A} (hp : p.IsHomogeneous 1) :
    ∃ h : H, g h = p := by
  have h : p ∈ homogeneousSubmodule Δ.support K 1 := hp
  rw [homogeneousSubmodule_one_eq_span_X] at h
  apply (show Submodule.span K (Set.range (X : Δ.support → A)) ≤ LinearMap.range (g) from ?_) h
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨cartanBasis H Δ i,Basis.constr_basis _ _ _ _⟩

theorem no_linear {p : A} (ha : p ∈ (R)) (hp : p.IsHomogeneous 1) : p = 0 := by
  obtain ⟨h,rfl⟩ := linear_form H Δ hp
  have hz : h = 0 := by
    apply Module.eval_apply_injective K
    apply Δ.toWeightBasis.ext
    intro i
    rw [RootPairing.Base.toWeightBasis_apply]
    change (Φ).root i h = (Φ).root i 0
    rw [map_zero]
    have he := (mem_ordinaryInvariants H Δ _).mp ha i
    rw [reflect_generator,sub_eq_self] at he
    exact (smul_eq_zero.mp he).resolve_right (line_ne_zero H Δ i)
  rw [hz,map_zero]

def quadratic : A := ∑ a : H.root, (rootLine H Δ a)^2

theorem quadratic_mem : quadratic H Δ ∈ (R) := by
  apply (mem_ordinaryInvariants H Δ _).mpr
  intro i
  rw [quadratic,map_sum]
  simp only [map_pow,reflect_rootLine]
  exact Equiv.sum_comp ((Φ).reflectionPerm i) fun a => rootLine H Δ a ^ 2

theorem quadratic_degree : (quadratic H Δ).IsHomogeneous 2 := by
  apply (homogeneousSubmodule Δ.support K 2).sum_mem
  intro a _
  exact (cartanPolynomialGenerator_isHomogeneous H Δ ((Φ).coroot a)).pow 2

theorem quadratic_ne (i : Δ.support) : quadratic H Δ ≠ 0 := by
  intro hz
  have he := congrArg (aeval (weightCoordinates H Δ ((Φ).root i))) hz
  rw [quadratic,map_sum,map_zero] at he
  simp only [map_pow,rootLine,eval_cartanPolynomialGenerator] at he
  apply RootPairing.IsAnisotropic.rootForm_root_ne_zero (P:=(Φ)) i.val
  exact (quadraticValue_apply H ((Φ).root i)).trans he

end BGG.Center.WeylReflectionPolynomial.Chevalley
