import BGG.Examples.Sl2.RootVerma
import BGG.Center.SimpleCharacter
import Mathlib.Tactic.NoncommRing

/-! The rank-one Casimir with the normalization used in §3.12. -/
set_option Elab.async false
noncomputable section
namespace BGG.Sl2
open Module LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "H" => diagonalSubalgebra
set_option maxHeartbeats 1150000
open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
local notation "R" => rootSystem H
local notation "Δ" => standardBase
local notation "U" => Verma.U
local notation "w" => diagonalWeight

open BGG.Sl2.Verma
local notation "X" => Verma.ι e
local notation "Y" => Verma.ι f
local notation "Z" => Verma.ι h

def casimir : U := Z * Z + (2 : ℂ) • (Z) + (4 : ℂ) • (Y * X)

def eigenvalue (z : ℂ) : ℂ := z ^ 2 + 2*z

private theorem lie_prod (u v t : U) : ⁅u,v*t⁆ = ⁅u,v⁆ * t + v * ⁅u,t⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

theorem lie_ZX : ⁅Z,X⁆ = (2:ℂ) • (X) := by rw [← LieHom.map_lie,lie_h_e,map_smul]
theorem lie_ZY : ⁅Z,Y⁆ = (-2:ℂ) • (Y) := by rw [← LieHom.map_lie,lie_h_f,map_smul]
theorem lie_XY : ⁅X,Y⁆ = (Z) := by rw [← LieHom.map_lie,lie_e_f]

theorem casimir_lie_h : ⁅Z,casimir⁆ = 0 := by
  simp only [casimir,lie_add,lie_smul,lie_prod,lie_ZX,lie_ZY,lie_self,
    smul_mul_assoc,mul_smul_comm,zero_mul,mul_zero]
  module

theorem casimir_lie_e : ⁅X,casimir⁆ = 0 := by
  have he : ⁅X,Z⁆ = -(2 : ℂ) • (X) := by rw [← lie_skew,lie_ZX,neg_smul]
  simp only [casimir,lie_add,lie_smul,lie_prod,he,lie_XY,lie_self,
    smul_mul_assoc,mul_smul_comm,mul_zero]
  calc
    _ = (2:ℂ) • (Z * X - X * Z) - (4:ℂ) • (X) := by module
    _ = 0 := by rw [← Ring.lie_def,lie_ZX]; module

theorem casimir_lie_f : ⁅Y,casimir⁆ = 0 := by
  have he : ⁅Y,Z⁆ = (2 : ℂ) • (Y) := by rw [← lie_skew,lie_ZY,neg_smul,neg_neg]
  have hf : ⁅Y,X⁆ = -(Z) := by rw [← lie_skew,lie_XY]
  simp only [casimir,lie_add,lie_smul,lie_prod,he,hf,lie_self,
    smul_mul_assoc,mul_smul_comm,zero_mul,mul_neg]
  calc
    _ = (2:ℂ) • (Z * Y - Y * Z) + (4:ℂ) • (Y) := by module
    _ = 0 := by rw [← Ring.lie_def,lie_ZY]; module

theorem casimir_central : casimir ∈ Subalgebra.center ℂ U := by
  apply Subalgebra.mem_center_iff.mpr
  intro a
  change Commute a casimir
  apply enveloping_induction (C := fun x => Commute x casimir)
  · intro r; exact Algebra.commutes r casimir
  · intro x
    apply sub_eq_zero.mp
    rw [← Ring.lie_def,decompose x]
    simp only [map_add,map_smul,add_lie,smul_lie,casimir_lie_h,casimir_lie_e,
      casimir_lie_f,smul_zero,add_zero]
  · exact fun _ _ ha hb => ha.mul_left hb
  · exact fun _ _ ha hb => ha.add_left hb

def centralCasimir : Subalgebra.center ℂ U := ⟨casimir,casimir_central⟩

theorem casimir_weight {V : Type*} [AddCommGroup V] [Module ℂ V] [Module U V]
    [IsScalarTower ℂ U V] [SMulCommClass U ℂ V]
    (z : ℂ) (v : V) (hv : Z • v = z • v) :
    casimir • v = eigenvalue z • v + (4:ℂ) • (Y • (X • v)) := by
  rw [casimir,add_smul,add_smul,mul_smul,smul_assoc,smul_assoc,mul_smul,hv,
    smul_comm (Z) z,hv]
  simp only [eigenvalue,pow_two,add_smul,mul_smul]

theorem casimir_delta_generator (z : ℂ) : casimir • generator z = eigenvalue z • generator z := by
  rw [casimir_weight z _ (h_generator z),e_generator,smul_zero,smul_zero,add_zero]

theorem centralCharacter_casimir (z : ℂ) :
    Center.centralCharacter H Δ (w z) centralCasimir = eigenvalue z := by
  let a := vermaComparison z
  have he := congrArg a (Center.central_smul_generator H Δ (w z) centralCasimir)
  rw [map_smul] at he
  change casimir • vermaComparison z _ = (a.restrictScalars ℂ) (_ • _) at he
  rw [map_smul,vermaComparison_generator,casimir_delta_generator] at he
  change _ = _ • vermaComparison z _ at he
  rw [vermaComparison_generator] at he
  exact smul_left_injective ℂ (generator_ne_zero z) he.symm

theorem eigenvalue_reflected (z : ℂ) : eigenvalue (-z-2) = eigenvalue z := by
  unfold eigenvalue
  ring

theorem casimir_verma (z : ℂ) (x : BGG.Verma.Space H Δ (w z)) :
    casimir • x = eigenvalue z • x := by
  rw [← centralCharacter_casimir]
  exact Center.central_smul H Δ (w z) centralCasimir x

theorem casimir_simple (z : ℂ) (x : BGG.Verma.SimpleQuotient H Δ (w z)) :
    casimir • x = eigenvalue z • x := by
  rw [← centralCharacter_casimir]
  exact Center.central_smul_simpleQuotient H Δ (w z) centralCasimir x

end BGG.Sl2
