import BGG.Examples.Sl4.SingularParameter
import BGG.Verma.ReflectionObstruction
import BGG.Verma.RankTwoShapovalov

/-! The extra primitive vector in the singular type A3 example, written
as a difference of two lowering words in the actual Verma module. -/
set_option Elab.async false
noncomputable section
namespace BGG.Examples.Sl4.Singular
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

open BGG.Verma
attribute [local instance] Verma.lieRingModule Verma.lieModule
local notation "G" => generatorBasis cartan standardBase
local notation "U" => UniversalEnvelopingAlgebra ℂ Algebra
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "M" => Space cartan standardBase
local notation "v" => generator cartan standardBase
local notation "J" => simpleLabel
local notation "eₛ" => fun i : Fin 3 => LieAlgebra.Basis.e (generatorBasis cartan standardBase) (simpleLabel i)
local notation "fₛ" => fun i : Fin 3 => LieAlgebra.Basis.f (generatorBasis cartan standardBase) (simpleLabel i)
local notation "hₛ" => fun i : Fin 3 => LieAlgebra.Basis.h' (generatorBasis cartan standardBase) (simpleLabel i)


theorem ends_commute : ⁅(fₛ) 0,(fₛ) 2⁆ = 0 := by
  apply orthogonal_lower_commute cartan Δ (J 0) (J 2) (label_injective.ne (by decide))
  exact cartan_entry 2 0

theorem lower_weight (i : Fin 3) (t : cartan) (x : M lam) (z : ℂ)
    (hx : ⁅(t:Algebra),x⁆ = z • x) :
    ⁅(t:Algebra),⁅(fₛ) i,x⁆⁆ = (z-aₛ i t) • ⁅(fₛ) i,x⁆ := by
  have hr : ⁅(t:Algebra),(fₛ) i⁆ = -(aₛ i t) • (fₛ) i := by
    have he := (G).baseSupp_apply_smul_f (J i) t
    rw [simple_root] at he
    rw [neg_smul,he,neg_neg]
    rfl
  rw [leibniz_lie,hr,smul_lie,hx,lie_smul,← add_smul,add_comm,sub_eq_add_neg]

def pair (j : Fin 3) : M lam := rankTwoFirst cartan Δ lam (J 1) (J j)

def triple (i j : Fin 3) : M lam := ⁅(fₛ) i,pair j⁆

theorem pair_weight (j : Fin 3) (t : cartan) :
    ⁅(t:Algebra),pair j⁆ = (lam t - aₛ j t - aₛ 1 t) • pair j := by
  refine lower_weight 1 t _ _ (lower_weight j t _ _ ?_)
  exact HighestWeightQuotient.cartan_generator cartan (nPos cartan Δ) lam t

theorem triple_weight (i j : Fin 3) (t : cartan) :
    ⁅(t:Algebra),triple i j⁆ = (lam t - aₛ j t - aₛ 1 t - aₛ i t) • triple i j :=
  lower_weight i t _ _ (pair_weight j t)

theorem raise_first (i j : Fin 3) (hi : i ≠ 1) (hj : j ≠ 1) (hij : i ≠ j) :
    ⁅(eₛ) i,triple i j⁆ = 0 := by
  have hw := pair_weight j ((hₛ) i)
  have h₀ : lam ((hₛ) i) - aₛ j ((hₛ) i) - aₛ 1 ((hₛ) i) = 0 := by
    rw [lam_coordinates,simple_coroot,simpleRoot_simpleCoroot,simpleRoot_simpleCoroot]
    fin_cases i <;> fin_cases j <;> first | exact (hi rfl).elim | exact (hj rfl).elim | exact (hij rfl).elim | norm_num
  rw [h₀,zero_smul] at hw
  have hk : ⁅(eₛ) i,pair j⁆ = 0 := by
    rw [pair,rankTwoFirst,leibniz_lie,(G).lie_e_f_ne _ _ (label_injective.ne hi),
      zero_lie,Center.raise_lowerVector_ne cartan Δ lam _ _ (label_injective.ne hij),lie_zero,add_zero]
  rw [triple,leibniz_lie,((G).sl2 (J i)).lie_e_f,hk,lie_zero,add_zero]
  exact hw

theorem raise_last (i j : Fin 3) (hj : j ≠ 1) (hij : i ≠ j) :
    ⁅(eₛ) j,triple i j⁆ = -⁅(fₛ) i,⁅(fₛ) 1,v lam⁆⁆ := by
  have hh : lam ((G).h' (J j)) = -1 := by
    rw [lam_coordinates]
    fin_cases j <;> first | exact (hj rfl).elim | rfl
  rw [triple,leibniz_lie,(G).lie_e_f_ne _ _ (label_injective.ne hij.symm),zero_lie,zero_add,
    pair,raising_rankTwoFirst_right cartan Δ lam _ _ (label_injective.ne hj.symm),hh,neg_one_smul,lie_neg]
  rfl

theorem raise_middle (i j : Fin 3) (hi : i ≠ 1) (hj : j ≠ 1) :
    ⁅(eₛ) 1,triple i j⁆ = ⁅(fₛ) i,⁅(fₛ) j,v lam⁆⁆ := by
  have hh : (G).baseSupp (J j) ((G).h' (J 1)) = -1 := by
    rw [cartan_entry]
    fin_cases j <;> first | exact (hj rfl).elim | rfl
  rw [triple,leibniz_lie,(G).lie_e_f_ne _ _ (label_injective.ne hi.symm),zero_lie,zero_add,
    pair,raising_rankTwoFirst_left cartan Δ lam _ _ (label_injective.ne hj.symm) hh,
    lam_middle,Nat.cast_zero,zero_add,one_smul]
  rfl

def primitive : M lam := triple 0 2 - triple 2 0

theorem raise_left : ⁅(eₛ) 0,primitive⁆ = ⁅(fₛ) 2,⁅(fₛ) 1,v lam⁆⁆ := by
  rw [primitive,lie_sub,raise_first 0 2 (by decide) (by decide) (by decide),
    raise_last 2 0 (by decide) (by decide),zero_sub,neg_neg]

theorem raise_right : ⁅(eₛ) 2,primitive⁆ = -⁅(fₛ) 0,⁅(fₛ) 1,v lam⁆⁆ := by
  rw [primitive,lie_sub,raise_last 0 2 (by decide) (by decide),
    raise_first 2 0 (by decide) (by decide) (by decide),sub_zero]

theorem raise_center : ⁅(eₛ) 1,primitive⁆ = 0 := by
  rw [primitive,lie_sub,raise_middle 0 2 (by decide) (by decide),
    raise_middle 2 0 (by decide) (by decide),← lie_lie,ends_commute,zero_lie]

end BGG.Examples.Sl4.Singular
