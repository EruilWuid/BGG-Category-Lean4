import BGG.Jantzen.ParameterSquareCentral
import BGG.Center.QuadraticCentralLift
import BGG.Verma.MaximalSupport

/-! The actual Jantzen filtration has no repeated nonzero terms. The proof uses
an actual maximal support weight, a two-step lattice lift, and a proved first-order
central-character obstruction; no semisimplicity or compatibility conjecture is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance] Verma.lieRingModule Verma.lieModule
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

/-- Every nonzero actual reduced Jantzen term strictly contains the following term. -/
theorem reducedFiltration_succ_lt (n : ℕ)
    (hn : reducedFiltration H Δ μ n ≠ ⊥) :
    reducedFiltration H Δ μ (n+1) < reducedFiltration H Δ μ n := by
  classical
  cases n with
  | zero =>
      rw [Nat.zero_add, reducedFiltration_zero, reducedFiltration_one]
      exact (Verma.maximalSubmodule_isCoatom H Δ μ).lt_top
  | succ n =>
      apply lt_of_le_of_ne (reducedFiltration_antitone H Δ μ (Nat.le_succ (n+1)))
      intro hplateau
      have hproper : reducedFiltration H Δ μ (n+1) ≠ ⊤ := by
        intro ht
        apply (Verma.maximalSubmodule_isCoatom H Δ μ).ne_top
        apply top_unique
        rw [← reducedFiltration_one H Δ μ, ← ht]
        exact reducedFiltration_antitone H Δ μ (by omega)
      obtain ⟨ν,v,hv,hvw,hv0,hmax⟩ :=
        Verma.submodule_exists_positive_maximal_weight H Δ μ
          (reducedFiltration H Δ μ (n+1)) hn
      have hν : ν ≠ μ := Verma.weight_ne_highest_of_mem_proper H Δ μ
        (reducedFiltration H Δ μ (n+1)) hproper hv hvw hv0
      have hle := Verma.weight_le_highest H Δ μ hvw hv0
      have hweight : v ∈ LieModule.weightSpace (Verma.Space H Δ μ) (μ+(ν-μ)) := by
        rw [show μ+(ν-μ)=ν by abel]
        exact hvw
      have he (i : Δ.support) (h : H) :
          ⁅(h : L),(generatorBasis H Δ).e i⁆ =
            (rootSystem H).root i h • (generatorBasis H Δ).e i := by
        simpa only [generatorBasis_baseSupp, LieSubalgebra.coe_bracket_of_module] using
          ((generatorBasis H Δ).baseSupp_apply_smul_e i h).symm
      have hzero (i : Δ.support)
          (w : LieModule.weightSpace (Verma.Space H Δ μ) (μ+(ν-μ+(rootSystem H).root i)))
          (hw : (w : Verma.Space H Δ μ) ∈ reducedFiltration H Δ μ (n+1)) : w = 0 := by
        apply Subtype.ext
        apply hmax i (Δ.isPos_of_mem_support i.property) w hw
        rw [show ν+(rootSystem H).root i = μ+(ν-μ+(rootSystem H).root i) by abel]
        exact w.property
      obtain ⟨x,hxn,hxw,hxv,hxe⟩ := exists_plateau_lift H Δ μ (n+1) (ν-μ)
        hplateau.symm ⟨v,hweight⟩ hv Δ.support
        (fun i => (rootSystem H).root i) (generatorBasis H Δ).e he hzero
      have hx0 : localEvaluate H Δ μ x ≠ 0 := by simpa only [hxv] using hv0
      have hz := central_character_difference_mem_parameter_sq H Δ μ (ν-μ) hxw hxe
        (Center.quadraticCentralLift H Δ)
      rw [show μ+(ν-μ)=ν by abel, Center.quadraticCentralLift_deformed_difference] at hz
      exact linear_parameter_smul_not_mem_sq H Δ μ _ _
        (Center.quadraticSlope_ne_zero_of_weightLE H Δ μ ν hle hν) hx0 hz

end BGG.Jantzen.Deformation



