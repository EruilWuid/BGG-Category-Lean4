import BGG.Lie.LoweringObstruction
import BGG.Verma.ReflectionTransfer
import BGG.Verma.LocallyNilpotent
import BGG.Verma.Support

/-! Detect a primitive vector in a proper quotient by ruling out an
impossible raising equation inside the original Verma module. -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

attribute [local instance] lieRingModule lieModule
local notation "G" => generatorBasis H Δ
local notation "ι" => UniversalEnvelopingAlgebra.ι K
local notation "R" => fun i : Δ.support => RootPairing.root (rootSystem H) i
variable (μ : H →ₗ[K] K) (i j : Δ.support)


theorem orthogonal_lower_commute (hij : i ≠ j) (hc : (G).baseSupp j ((G).h' i) = 0) :
    ⁅(G).f i,(G).f j⁆ = 0 := by
  have ht : ((G).sl2 i).HasPrimitiveVectorWith ((G).f j) (0 : K) := by
    refine ⟨((G).sl2 j).f_ne_zero,?_,(G).lie_e_f_ne i j hij⟩
    have he := (G).baseSupp_apply_smul_f j ((G).h' i)
    rw [hc,zero_smul] at he
    exact (neg_eq_zero.mp he.symm).trans (zero_smul K _).symm
  have he := ht.pow_toEnd_f_eq_zero_of_eq_nat (n:=0) (by simp)
  simpa only [Nat.zero_add,pow_one,LieModule.toEnd_apply_apply] using he

theorem other_lower_not_in_reflection (hi : μ ((G).h' i) = (0 : ℕ)) (hij : i ≠ j) :
    Center.lowerVector H Δ μ j 1 ∉ (Center.reflectionVermaHom H Δ μ i 0 hi).range := by
  let g := Center.reflectionVermaHom H Δ μ i 0 hi
  have hg := reflectionVermaHom_injective H Δ μ i 0 hi
  rintro ⟨u,hu⟩
  change g u = _ at hu
  have hne : u ≠ 0 := by
    intro hz
    exact Center.lowerVector_ne_zero H Δ μ j 1 (hu.symm.trans (by rw [hz,map_zero]))
  have hw : u ∈ LieModule.weightSpace _ (μ - (G).baseSupp j) := by
    rw [LieModule.mem_weightSpace]
    intro t
    change ι (t:L) • u = _
    apply hg
    change g (ι (t:L) • u) = g _
    rw [map_smul,g.map_smul_of_tower,hu]
    have hw' := Center.lowerVector_weight H Δ μ j 1 t
    simp only [Nat.cast_one,one_mul] at hw'
    exact hw'
  obtain ⟨c,he⟩ := weight_le_highest H Δ _ hw hne
  have he' : positiveCombination (k:=K) (R) (c + Finsupp.single i 1) =
      positiveCombination (k:=K) (R) (Finsupp.single j 1) := by
    rw [map_add,← he,positiveCombination_single,positiveCombination_single]
    simp only [generatorBasis_baseSupp,Nat.zero_add,Nat.cast_one,one_smul]
    abel
  have hf := positiveCombination_injective (k:=K) (α:=(R)) Δ.linearIndepOn_root he'
  have ha := DFunLike.congr_fun hf i
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hij] at ha
  omega

theorem no_raise_to_other_lower (hi : μ ((G).h' i) = (0 : ℕ)) (hij : i ≠ j)
    (hc : (G).baseSupp j ((G).h' i) = 0) (u : Space H Δ μ)
    (hu : ⁅(G).h i,u⁆ = (-2 : K) • u) :
    ⁅(G).e i,u⁆ ≠ Center.lowerVector H Δ μ j 1 := by
  intro he
  let P := (Center.reflectionVermaHom H Δ μ i 0 hi).range
  let Q := Space H Δ μ ⧸ P
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=Q)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=Q)
  have hf : Center.lowerVector H Δ μ i 1 ∈ P :=
    ⟨_,Center.reflectionVermaHom_generator H Δ μ i 0 hi⟩
  have hw : ⁅(G).f i,⁅(G).e i,u⁆⁆ ∈ P := by
    rw [he,show (1:ℕ) = 0+1 from rfl,Center.lowerVector_succ,Center.lowerVector_zero,
      leibniz_lie,orthogonal_lower_commute H Δ i j hij hc,zero_lie,zero_add]
    rw [show (1:ℕ) = 0+1 from rfl,Center.lowerVector_succ,Center.lowerVector_zero] at hf
    exact P.smul_mem (ι ((G).f j)) hf
  let v : Q := P.mkQ u
  have hhv : ⁅(G).h i,v⁆ = (-2 : K) • v := by
    exact (congrArg P.mkQ hu).trans (P.mkQ.map_smul_of_tower _ _)
  have hfv : ⁅(G).f i,⁅(G).e i,v⁆⁆ = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hw
  obtain ⟨n,_,hn⟩ := exists_lower_pow_mem_reflection_range H Δ μ i 0 hi u 0
  have ht : (LieModule.toEnd K L Q ((G).f i) ^ n) v = 0 := by
    rw [toEnd_pow_of_enveloping]
    exact (Submodule.Quotient.mk_eq_zero P).mpr hn
  have hz := FiniteRepresentationSl2.eq_zero_of_lowering_terminates ((G).sl2 i) hhv hfv ⟨n,ht⟩
  apply other_lower_not_in_reflection H Δ μ i j hi hij
  rw [← he]
  exact P.smul_mem (ι ((G).e i)) ((Submodule.Quotient.mk_eq_zero P).mp hz)

end BGG.Verma
