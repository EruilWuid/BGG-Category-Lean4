import BGG.CategoryO.KrullSchmidtExchange
import Mathlib.RingTheory.FiniteLength

/-! Finite indecomposable families are unique up to a matching of their
terms by actual linear isomorphisms. -/
set_option Elab.async false
noncomputable section
namespace BGG.KrullSchmidt
open Module
open scoped Classical
universe u v
variable {R : Type u} [Ring R]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
theorem matched {I J : Type} (P : I → ModuleCat.{v} R) (Q : J → ModuleCat.{v} R)
    [Fintype I] [Fintype J] (e : (∀ i, ↥(P i)) ≃ₗ[R] (∀ j, ↥(Q j)))
    (hp : ∀ i, ModuleIndecomposable R (P i)) (hq : ∀ j, ModuleIndecomposable R (Q j))
    (hf : ∀ i, IsFiniteLength R (P i)) :
    ∃ σ : I ≃ J, ∀ i, Nonempty (P i ≃ₗ[R] Q (σ i)) := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    let : IsEmpty J := ⟨fun j => by
      let := (hq j).1
      obtain ⟨x,hx⟩ := exists_ne (0 : Q j)
      have hz : (Pi.single j x : ∀ k, ↥(Q k)) = 0 := e.symm.injective (Subsingleton.elim _ _)
      have he := congrFun hz j
      rw [Pi.single_eq_same] at he
      exact hx he⟩
    exact ⟨Equiv.equivOfIsEmpty I J,fun i => (h.false i).elim⟩
  | inr h =>
    let i := h.some
    obtain ⟨hn,ha⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp (hf i)
    obtain ⟨j,hij,⟨rem⟩⟩ := exchange P Q e i (hp i) hq
    let P' := fun k : {k // k ≠ i} => P k.val
    let Q' := fun k : {k // k ≠ j} => Q k.val
    obtain ⟨σ,hσ⟩ := matched P' Q' rem (fun k => hp k.val) (fun k => hq k.val) (fun k => hf k.val)
    let a := Equiv.optionSubtypeNe i
    let b := Equiv.optionSubtypeNe j
    let g := a.symm.trans ((Equiv.optionCongr σ).trans b)
    refine ⟨g,fun k => ?_⟩
    obtain ⟨t,rfl⟩ := a.surjective k
    rw [show g (a t) = b ((Equiv.optionCongr σ) t) from by simp [g]]
    cases t with
    | none => exact hij
    | some t => exact hσ t
termination_by Fintype.card I
decreasing_by
  have hc := Fintype.card_congr (Equiv.optionSubtypeNe i)
  rw [Fintype.card_option] at hc
  exact Nat.lt_of_succ_le hc.le

variable {I J : Type} (P : I → ModuleCat.{v} R) (Q : J → ModuleCat.{v} R)

theorem unique {M : Type v} [AddCommGroup M] [Module R M] [Fintype I] [Fintype J]
    (h : IsFiniteLength R M)
    (p : M ≃ₗ[R] (∀ i, ↥(P i))) (q : M ≃ₗ[R] (∀ j, ↥(Q j)))
    (hp : ∀ i, ModuleIndecomposable R (P i)) (hq : ∀ j, ModuleIndecomposable R (Q j)) :
    ∃ σ : I ≃ J, ∀ i, Nonempty (P i ≃ₗ[R] Q (σ i)) := by
  refine matched P Q (p.symm.trans q) hp hq ?_
  intro i
  let f := p.symm.toLinearMap.comp (LinearMap.single R (fun j => ↥(P j)) i)
  apply IsFiniteLength.of_injective (f:=f) h
  intro x y he
  have hxy := congrFun (p.symm.injective he) i
  simpa only [LinearMap.single_apply, Pi.single_eq_same] using hxy

end BGG.KrullSchmidt
