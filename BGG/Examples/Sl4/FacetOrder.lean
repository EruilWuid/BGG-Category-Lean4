import BGG.Examples.Sl4.FacetComparison

/-! The ordinary positive-root order of §0.6 need not give constant
comparisons with a fixed dot translate on a chamber. The Weyl element
is the one already used in the type A₃ example of §5.5. -/
set_option Elab.async false
noncomputable section
namespace BGG.Examples.Sl4
open Module LieAlgebra LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight
open scoped Classical
local notation "Δ" => standardBase
local notation "Φ" => rootSystem cartan
local notation "ρ" => Center.rho cartan standardBase
local notation "Wt" => cartan →ₗ[ℂ] ℂ
local notation "aₛ" => simpleRoot
local notation "dot" => Center.dotAction cartan standardBase
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

local notation "g" => counterWeyl
local notation "roots" => fun i : standardBase.support => RootPairing.root (Φ) i
local notation "leW" => WeightLE (k:=ℂ) (roots)

def simpleLabel (i : Fin 3) : standardBase.support := ⟨simpleIndex i,by simp [standardBase,simpleSupport]⟩

theorem action_first : (g).val.weightEquiv (aₛ 0) = -aₛ 2 := by
  have he := counterWeyl_shift
  rw [counterWeight,sub_add_cancel] at he
  exact he

theorem adjacent_action (i : Fin 3) (j k : Fin 4) :
    simpleWeyl i • rootWeight j k = rootWeight
      (Equiv.swap i.castSucc i.succ j) (Equiv.swap i.castSucc i.succ k) := by
  by_cases h : j=k
  · subst k
    have he (a : Fin 4) : rootWeight a a = 0 := by ext; simp [rootWeight]
    rw [he,smul_zero,he]
  · have hi : i.castSucc ≠ i.succ := by intro he; have := congrArg Fin.val he; simp at this
    exact reflection_rootWeight _ _ j k hi h

theorem action_second : (g).val.weightEquiv (aₛ 1) = -(aₛ 0 + aₛ 1) := by
  change counterWeyl • rootWeight 1 2 = -(rootWeight 0 1 + rootWeight 1 2)
  simp only [counterWeyl,mul_smul,adjacent_action]
  rw [rootWeight_add,← rootWeight_swap]
  rfl

theorem action_third : (g).val.weightEquiv (aₛ 2) = aₛ 0 := by
  change counterWeyl • rootWeight 2 3 = rootWeight 0 1
  simp only [counterWeyl,mul_smul,adjacent_action]
  rfl

def changeAt (x : Wt) := (x-ρ) - dot (g).val (x-ρ)

theorem changeAt_eq (x : Wt) : changeAt x = x - (g).val.weightEquiv x := by
  rw [changeAt,Center.dotAction,sub_add_cancel]
  abel

theorem first_difference :
    changeAt shiftedFirst = (5:ℂ) • aₛ 0 + (4:ℂ) • aₛ 1 + (7:ℂ) • aₛ 2 := by
  rw [changeAt_eq]
  simp only [shiftedFirst,map_add,map_smul,action_first,action_second,action_third]
  module

theorem second_difference :
    changeAt shiftedSecond = aₛ 0 - (4:ℂ) • aₛ 1 + (3:ℂ) • aₛ 2 := by
  rw [changeAt_eq]
  simp only [shiftedSecond,map_sub,map_smul,action_first,action_second]
  module

theorem first_strict : leW (dot (g).val (shiftedFirst-ρ)) (shiftedFirst-ρ) ∧
    dot (g).val (shiftedFirst-ρ) ≠ shiftedFirst-ρ := by
  let c := Finsupp.single (simpleLabel 0) 5 + Finsupp.single (simpleLabel 1) 4 +
    Finsupp.single (simpleLabel 2) (7:ℕ)
  have he : changeAt shiftedFirst = positiveCombination (k:=ℂ) (roots) c := by
    rw [first_difference]
    simp only [c,map_add,positiveCombination_single,simpleLabel,root_simpleIndex]
    norm_num
  refine ⟨⟨c,he⟩,?_⟩
  intro hh
  have hc : positiveCombination (k:=ℂ) (roots) c = positiveCombination (k:=ℂ) (roots) 0 := by
    rw [← he,changeAt,hh,sub_self,map_zero]
  have hz := positiveCombination_injective (k:=ℂ) (α:=(roots)) (Δ).linearIndepOn_root hc
  have ht := DFunLike.congr_fun hz (simpleLabel 0)
  simp only [c,Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.zero_apply] at ht
  omega

theorem second_not_le : ¬ leW (dot (g).val (shiftedSecond-ρ)) (shiftedSecond-ρ) := by
  rintro ⟨c,hc⟩
  change changeAt shiftedSecond = _ at hc
  have he : positiveCombination (k:=ℂ) (roots) (c + Finsupp.single (simpleLabel 1) 4) =
      positiveCombination (k:=ℂ) (roots) (Finsupp.single (simpleLabel 0) 1 +
        Finsupp.single (simpleLabel 2) 3) := by
    simp only [map_add,positiveCombination_single,← hc,second_difference,simpleLabel,root_simpleIndex]
    norm_num
    module
  have ht := positiveCombination_injective (k:=ℂ) (α:=(roots)) (Δ).linearIndepOn_root he
  have h := DFunLike.congr_fun ht (simpleLabel 1)
  have h₀ : simpleLabel 0 ≠ simpleLabel 1 := fun e =>
    (by decide : (0:Fin 3) ≠ 1) (simpleIndex_injective (congrArg Subtype.val e))
  have h₂ : simpleLabel 2 ≠ simpleLabel 1 := fun e =>
    (by decide : (2:Fin 3) ≠ 1) (simpleIndex_injective (congrArg Subtype.val e))
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne h₀.symm,
    Finsupp.single_eq_of_ne h₂.symm] at h
  omega

theorem facet_weight_order_counterexample :
    ∃ x y : Wt, ∃ u : Weyl, Center.IntegralWeight cartan Δ x ∧ Center.IntegralWeight cartan Δ y ∧
      y+ρ ∈ FacetSigns.facet realWall (x+ρ) ∧ FacetSigns.regular realWall (x+ρ) ∧
      leW (dot u.val x) x ∧ dot u.val x ≠ x ∧ ¬ leW (dot u.val y) y := by
  refine ⟨shiftedFirst-ρ,shiftedSecond-ρ,(g),both_integral.1,both_integral.2,?_,?_,
    first_strict.1,first_strict.2,second_not_le⟩
  · rw [sub_add_cancel,sub_add_cancel];exact same_open_facet.1
  · rw [sub_add_cancel];exact same_open_facet.2

end BGG.Examples.Sl4
