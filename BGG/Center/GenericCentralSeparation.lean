import BGG.Center.Surjective
import BGG.Weight.DominantDotBruhat
import Mathlib.Data.Set.Finite.Lattice

/-! Common regular displacement separates distinct ordinary highest weights by central characters. -/

noncomputable section

namespace BGG.Center

open LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => rho H Δ
local notation "Λ" => H →ₗ[K] K

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

theorem dotAction_add_rho_direction (w : W) (μ : Λ) (t : K) :
    dotAction H Δ w.val (μ+t • ρ) = dotAction H Δ w.val μ + t • (w.val.weightEquiv ρ) := by
  unfold dotAction
  rw [show μ+t • ρ+ρ = μ+ρ+t • ρ by abel,map_add,map_smul]
  abel

/-- An element fixing the regular direction rho in the ordinary action is the identity. -/
theorem eq_one_of_weightEquiv_rho (w : W) (hw : w.val.weightEquiv ρ = ρ) : w = 1 := by
  have hdom : DominantIntegral H Δ (0 : Λ) := fun _ => ⟨0,by simp⟩
  apply dominant_weylDot_injective H Δ hdom
  change dotAction H Δ w.val 0 = dotAction H Δ 1 0
  rw [dotAction,dotAction_one,zero_add,hw,sub_self]

/-- For different weights there is a common displacement on the rho line at which their dot orbits are disjoint. -/
theorem exists_rho_shift_separating_dot_orbits (μ ν : Λ) (hμν : μ ≠ ν) :
    ∃ t : K, ∀ w : W, dotAction H Δ w.val (ν+t • ρ) ≠ μ+t • ρ := by
  classical
  letI := rootAutomorphism_finite (rootSystem H)
  let S (w : W) : Set K := {t | dotAction H Δ w.val (ν+t • ρ) = μ+t • ρ}
  have hS (w : W) : (S w).Subsingleton := by
    intro a ha b hb
    by_cases hw : w=1
    · subst w
      have he : ν+a • ρ = μ+a • ρ := by simpa [S] using ha
      exact False.elim (hμν (add_right_cancel he).symm)
    · let z := w.val.weightEquiv ρ - ρ
      have hz : z ≠ 0 := fun h => hw (eq_one_of_weightEquiv_rho H Δ w (sub_eq_zero.mp h))
      have he (t : K) (ht : t ∈ S w) : t • z = μ - dotAction H Δ w.val ν := by
        change dotAction H Δ w.val (ν+t • ρ) = μ+t • ρ at ht
        rw [dotAction_add_rho_direction] at ht
        calc
          _ = t • (w.val.weightEquiv ρ) - t • ρ := smul_sub _ _ _
          _ = (dotAction H Δ w.val ν+t • (w.val.weightEquiv ρ))-(dotAction H Δ w.val ν+t • ρ) := by abel
          _ = (μ+t • ρ)-(dotAction H Δ w.val ν+t • ρ) := by rw [ht]
          _ = _ := by abel
      have hc : (a-b) • z = 0 := by
        calc
          _ = a • z - b • z := sub_smul a b z
          _ = 0 := by rw [he a ha,he b hb,sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hc).resolve_right hz)
  obtain ⟨t,ht⟩ := (Set.finite_iUnion (fun w : W => (hS w).finite)).exists_notMem
  exact ⟨t,fun w hw => ht (Set.mem_iUnion.mpr ⟨w,hw⟩)⟩

/-- At some common scalar displacement actual Harish-Chandra central characters separate any two weights. -/
theorem exists_rho_shift_distinguishing_central_character (μ ν : Λ) (hμν : μ ≠ ν) :
    ∃ (t : K) (z : Subalgebra.center K U),
      centralCharacter H Δ (μ+t • ρ) z ≠ centralCharacter H Δ (ν+t • ρ) z := by
  obtain ⟨t,ht⟩ := exists_rho_shift_separating_dot_orbits H Δ μ ν hμν
  refine ⟨t,?_⟩
  by_contra! hv
  have he : centralCharacter H Δ (μ+t • ρ) = centralCharacter H Δ (ν+t • ρ) := AlgHom.ext hv
  obtain ⟨w,hw⟩ := weylDotOrbit_of_centralCharacter_eq H Δ (harishChandraInvariantHom_surjective H Δ) _ _ he
  exact ht w hw

end BGG.Center
