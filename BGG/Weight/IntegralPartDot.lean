import BGG.Weight.IntegralPartAddition
import BGG.Weight.RootCosetRhoShift
import BGG.Jantzen.IntegralSubsystemLength

/-! §7.4(a),(b). The projection at the moved weight uses its own integral
subsystem. We first check that this subsystem is unchanged. -/
set_option Elab.async false
noncomputable section
namespace BGG.Weight.RootCosetIntegralPart
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "R" => rootSystem H
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "ρ" => Center.rho H Δ
local notation "dot" => Center.dotAction H Δ
variable (x : H →ₗ[K] K) (g : rootCosetStabilizer H x)

theorem dot_sub_mem_lattice : dot g.val x - x ∈ rootLattice H := by
  have hg : g.val ∈ rootCosetStabilizer H (x+ρ) := by
    rw [rootCosetStabilizer_add_rho]
    exact g.property
  rw [Center.dotAction,sub_sub,add_comm (ρ) x]
  exact hg.2

theorem integralRoot_dot [IsAlgClosed K] (a : H.root) : IntegralRoot H (dot g.val x) a ↔ IntegralRoot H x a :=
  Jantzen.Deformation.integralRoot_iff_of_sub_mem_rootLattice H x _ (dot_sub_mem_lattice H Δ x g) a

theorem integralPart_dot [IsAlgClosed K] : integralPart H (dot g.val x) = dot g.val (integralPart H x) := by
  exact (project_same_subsystem H Δ (integralRoot_dot H Δ x g) _).trans (project_dot H Δ x g x)

theorem dot_displacement :
    x - dot g.val x = integralPart H x - dot g.val (integralPart H x) := by
  have hd := displacement H x x g
  change g.val.weightEquiv x - x = g.val.weightEquiv (integralPart H x) - integralPart H x at hd
  rw [Center.dotAction,Center.dotAction,map_add,map_add]
  calc
    _ = -(g.val.weightEquiv x-x)-(g.val.weightEquiv (ρ)-(ρ)) := by abel
    _ = _ := by rw [hd]; abel

theorem dot_fixed_iff : dot g.val x = x ↔ dot g.val (integralPart H x) = integralPart H x := by
  exact eq_comm.trans (sub_eq_zero.symm.trans
    ((Iff.of_eq (congrArg (fun z : Wt => z = 0) (dot_displacement H Δ x g))).trans
      (sub_eq_zero.trans eq_comm)))

theorem full_dot_stabilizer (w : (R).weylGroup) :
    dot w.val x = x ↔ ∃ _h : w.val ∈ rootCosetStabilizer H x, dot w.val (integralPart H x) =
      integralPart H x := by
  constructor
  · intro he
    have hg : w.val ∈ rootCosetStabilizer H x := by
      rw [← rootCosetStabilizer_add_rho H Δ,mem_rootCosetStabilizer_iff]
      refine ⟨w.property,?_⟩
      have hf : w.val.weightEquiv (x+ρ) = x+ρ := sub_eq_iff_eq_add.mp he
      rw [hf,sub_self]
      exact (rootLattice H).zero_mem
    exact ⟨hg,(dot_fixed_iff H Δ x ⟨w.val,hg⟩).mp he⟩
  · rintro ⟨h,he⟩
    exact (dot_fixed_iff H Δ x ⟨w.val,h⟩).mpr he

end BGG.Weight.RootCosetIntegralPart
