import BGG.CategoryO.KrullSchmidtCorner
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Option

/-! A selected indecomposable factor can be exchanged against one summand
of the other decomposition. Cancelling leaves isomorphic complements. -/
set_option Elab.async false
noncomputable section
namespace BGG.KrullSchmidt
open Module
open scoped Classical
universe u v
variable {R : Type u} [Ring R]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
variable {I J : Type} (P : I → ModuleCat.{v} R) (Q : J → ModuleCat.{v} R)

def splitAt (i : I) :
    (∀ i, ↥(P i)) ≃ₗ[R] (P i × (∀ k : {k // k ≠ i}, ↥(P k.val))) where
  __ := Equiv.piSplitAt i (fun k => ↥(P k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem splitAt_single (i : I) (x : P i) :
    (splitAt P i).symm (x,0) = Pi.single i x := by
  apply (splitAt P i).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Prod.ext
  · change x = (Pi.single i x : ∀ k, ↥(P k)) i
    rw [Pi.single_eq_same]
  · funext j
    change (0 : P j.val) = (Pi.single i x : ∀ k, ↥(P k)) j.val
    rw [Pi.single_eq_of_ne j.property]

def entry (e : (∀ i, ↥(P i)) ≃ₗ[R] (∀ j, ↥(Q j))) (i : I) (j : J) : P i →ₗ[R] Q j :=
  (LinearMap.proj j).comp (e.toLinearMap.comp (LinearMap.single R (fun k => ↥(P k)) i))

theorem diagonal [Fintype J] (e : (∀ i, ↥(P i)) ≃ₗ[R] (∀ j, ↥(Q j))) (i : I) :
    (∑ j, (entry Q P e.symm j i).comp (entry P Q e i j) : Module.End R (P i)) = 1 := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  let a := (LinearMap.proj i).comp e.symm.toLinearMap
  change ∑ j, a (Pi.single j (e (Pi.single i x) j)) = x
  rw [← map_sum, LinearMap.sum_single_apply (fun j => ↥(Q j))]
  change e.symm (e (Pi.single i x)) i = x
  rw [LinearEquiv.symm_apply_apply,Pi.single_eq_same]

theorem exchange [Fintype J] (e : (∀ i, ↥(P i)) ≃ₗ[R] (∀ j, ↥(Q j))) (i : I)
    [IsNoetherian R (P i)] [IsArtinian R (P i)]
    (hp : ModuleIndecomposable R (P i)) (hq : ∀ j, ModuleIndecomposable R (Q j)) :
    ∃ j, Nonempty (P i ≃ₗ[R] Q j) ∧ Nonempty
      ((∀ k : {k // k ≠ i}, ↥(P k.val)) ≃ₗ[R] (∀ k : {k // k ≠ j}, ↥(Q k.val))) := by
  let := local_end hp
  obtain ⟨j,_,hj⟩ := IsLocalRing.exists_of_isUnit_sum
    ((diagonal P Q e i).symm ▸ (isUnit_one : IsUnit (1 : Module.End R (P i))))
  let u := LinearEquiv.ofBijective (entry P Q e i j)
    (corner_bijective hp.1 (hq j) _ (entry Q P e.symm j i) hj)
  refine ⟨j,⟨u⟩,?_⟩
  let f := (splitAt P i).symm.trans (e.trans (splitAt Q j))
  refine ⟨cancel f u ?_⟩
  intro a
  change e ((splitAt P i).symm (a,0)) j = _
  rw [splitAt_single]
  rfl

end BGG.KrullSchmidt
