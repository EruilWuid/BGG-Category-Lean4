import BGG.Examples.Sl4.FacetOrder
import BGG.Verma.SimpleHom
import BGG.Verma.RootWallGramKernel

/-! The singular weight of the example in §6.5 for the actual matrix
algebra sl(4). Its rho shift is the second fundamental weight. -/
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


def omegaTwo : Wt where
  toFun h := h.val.val 0 0 + h.val.val 1 1
  map_add' h k := by
    change h.val.val 0 0 + k.val.val 0 0 + (h.val.val 1 1 + k.val.val 1 1) =
      h.val.val 0 0 + h.val.val 1 1 + (k.val.val 0 0 + k.val.val 1 1)
    abel
  map_smul' c h := by
    change c*h.val.val 0 0 + c*h.val.val 1 1 = c*(h.val.val 0 0 + h.val.val 1 1)
    rw [mul_add]

def lam : Wt := omegaTwo - ρ

theorem label_injective : Function.Injective simpleLabel :=
  fun _ _ h => simpleIndex_injective (congrArg Subtype.val h)

theorem label_exhaustive (a : standardBase.support) : ∃ i : Fin 3, J i = a := by
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp (show a.val ∈ simpleSupport from a.property)
  exact ⟨i,Subtype.ext he⟩

theorem simple_coroot (i : Fin 3) : (hₛ) i = simpleCoroot i :=
  (show (G).h' (J i) = (Φ).coroot (simpleIndex i) from
    Subtype.ext (generatorBasis_h cartan Δ (J i))).trans (coroot_simpleIndex i)

theorem simple_root (i : Fin 3) : (G).baseSupp (J i) = aₛ i :=
  (generatorBasis_baseSupp cartan Δ (J i)).trans (root_simpleIndex i)

theorem cartan_entry (i j : Fin 3) :
    (G).baseSupp (J i) ((hₛ) j) =
      (!![2,-1,0; -1,2,-1; 0,-1,2] : Matrix (Fin 3) (Fin 3) ℂ) i j := by
  rw [simple_root,simple_coroot,simpleRoot_simpleCoroot]

theorem lam_coordinates (i : Fin 3) : lam ((hₛ) i) = ![-1,0,-1] i := by
  rw [lam,LinearMap.sub_apply,simple_coroot,rho_simpleCoroot]
  fin_cases i <;> norm_num [omegaTwo,simpleCoroot,diagonal,Matrix.diagonal_apply]

theorem lam_middle : lam ((hₛ) 1) = (0 : ℕ) := by rw [lam_coordinates,Nat.cast_zero];rfl

def midWeight : Wt := lam - ((0+1 : ℕ) : ℂ) • (G).baseSupp (J 1)

theorem midWeight_eq : midWeight = lam - aₛ 1 := by simp only [midWeight,Nat.zero_add,Nat.cast_one,one_smul,simple_root]

theorem midWeight_coordinates (i : Fin 3) : midWeight ((hₛ) i) = ![0,-2,0] i := by
  rw [midWeight,LinearMap.sub_apply,LinearMap.smul_apply,lam_coordinates,cartan_entry]
  fin_cases i <;> norm_num

theorem midWeight_ne : midWeight ≠ lam := by
  intro h
  have ht := congrArg (fun a : Wt => a ((hₛ) 1)) h
  norm_num [lam_coordinates,midWeight_coordinates] at ht

def embed : M midWeight →ₗ[U] M lam := Center.reflectionVermaHom cartan Δ lam (J 1) 0 lam_middle

theorem embed_injective : Function.Injective embed :=
  reflectionVermaHom_injective cartan Δ lam (J 1) 0 lam_middle

theorem embed_generator : embed (v midWeight) = ⁅(fₛ) 1,v lam⁆ := by
  exact (Center.reflectionVermaHom_generator cartan Δ lam (J 1) 0 lam_middle).trans
    (Center.lowerVector_succ cartan Δ lam (J 1) 0)

theorem embed_le : embed.range ≤ maximalSubmodule cartan Δ lam :=
  hom_range_le_maximal_of_ne cartan Δ embed embed_injective midWeight_ne

end BGG.Examples.Sl4.Singular
