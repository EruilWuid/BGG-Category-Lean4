import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.RingTheory.Coprime.Lemmas

/-! Generalized eigenspace decomposition from an explicitly split annihilator. -/
noncomputable section
namespace BGG
open Polynomial Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Coprime polynomial factors split the kernel of their product. -/
theorem ker_aeval_prod (f : Module.End K V) {ι : Type*} (s : Finset ι)
    (p : ι → Polynomial K) (hp : (s : Set ι).Pairwise fun i j => IsCoprime (p i) (p j)) :
    LinearMap.ker (Polynomial.aeval f (∏ i ∈ s, p i)) =
      ⨆ i ∈ s, LinearMap.ker (Polynomial.aeval f (p i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Module.End.one_eq_id]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ← Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime f]
    · rw [ih (hp.mono (Finset.subset_insert i s))]
      rw [Finset.iSup_insert]
    · exact IsCoprime.prod_right fun j hj => hp (by simp) (by simp [hj]) (by
        intro he; exact hi (he ▸ hj))

/-- A product of split linear factors annihilating an endomorphism guarantees
that its generalized eigenspaces span. No dimension or algebraic-closure assumption is needed. -/
theorem iSup_maxGenEigenspace_eq_top_of_split_annihilator
    (f : Module.End K V) (roots : List K)
    (h : (roots.map fun a => f - algebraMap K (Module.End K V) a).prod = 0) :
    ⨆ a, f.maxGenEigenspace a = ⊤ := by
  classical
  let p : K → Polynomial K := fun a => (X - C a) ^ roots.count a
  have hp : (roots.toFinset : Set K).Pairwise fun a b => IsCoprime (p a) (p b) := by
    intro a ha b hb hab
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit).pow
  have hz : Polynomial.aeval f (∏ a ∈ roots.toFinset, p a) = 0 := by
    rw [← Finset.prod_list_map_count roots (fun a => (X - C a : Polynomial K))]
    simpa only [map_list_prod, List.map_map, Function.comp_def, map_sub, aeval_X, aeval_C] using h
  have hk := ker_aeval_prod f roots.toFinset p hp
  rw [hz, LinearMap.ker_zero] at hk
  apply top_unique
  rw [hk]
  refine iSup_le fun a => iSup_le fun ha => ?_
  have he : LinearMap.ker (Polynomial.aeval f (p a)) = f.genEigenspace a (roots.count a) := by
    simp only [p, map_pow, map_sub, aeval_X, aeval_C,
      Module.End.genEigenspace_nat, Algebra.algebraMap_eq_smul_one]
  rw [he]
  exact ((f.genEigenspace a).mono le_top).trans (le_iSup (fun a => f.maxGenEigenspace a) a)

/-- An intertwining map transports any product of shifted operators. -/
theorem map_split_operator_product {W : Type*} [AddCommGroup W] [Module K W]
    (f : Module.End K V) (g : Module.End K W) (i : W →ₗ[K] V)
    (hi : ∀ w, i (g w) = f (i w)) (roots : List K) (w : W) :
    i ((roots.map fun a => g - algebraMap K (Module.End K W) a).prod w) =
      (roots.map fun a => f - algebraMap K (Module.End K V) a).prod (i w) := by
  induction roots with
  | nil => rfl
  | cons a roots ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply,
      LinearMap.sub_apply, Module.algebraMap_end_apply, map_sub, map_smul, hi, ih]

end BGG




