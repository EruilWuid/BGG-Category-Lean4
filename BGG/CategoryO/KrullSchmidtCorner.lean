import BGG.Verma.Indecomposable
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.LinearAlgebra.Projection

/-! The two module-theoretic ingredients of uniqueness in Krull--Schmidt.
This proof applies to left modules over a possibly noncommutative ring. -/
set_option Elab.async false
noncomputable section
namespace BGG.KrullSchmidt
open Module
open scoped Classical
universe u v
variable {R : Type u} [Ring R]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {A B C D : Type v} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [Module R A] [Module R B] [Module R C] [Module R D]

theorem local_end [IsNoetherian R A] [IsArtinian R A]
    (ha : ModuleIndecomposable R A) : IsLocalRing (Module.End R A) := by
  let := ha.1
  constructor
  intro f g h
  obtain ⟨b,hb⟩ := Filter.eventually_atTop.mp f.eventually_isCompl_ker_pow_range_pow
  let n := b + 1
  have hc := hb n (Nat.le_succ b)
  rcases ha.2 _ _ hc with hk|hr
  · left
    apply (Module.End.isUnit_iff f).mpr
    apply IsArtinian.bijective_of_injective_endomorphism
    intro x y he
    apply LinearMap.ker_eq_bot.mp hk
    rw [show n = b+1 from rfl, pow_succ,Module.End.mul_apply,Module.End.mul_apply,he]
  · have hn : IsNilpotent f := ⟨n,LinearMap.range_eq_bot.mp hr⟩
    right
    rw [show g = 1-f from by rw [← h,add_sub_cancel_left]]
    exact hn.isUnit_one_sub

theorem complement (i : A →ₗ[R] C) (p : C →ₗ[R] A)
    (h : Function.Bijective (p.comp i)) : IsCompl i.range p.ker := by
  constructor
  · refine Submodule.disjoint_def.mpr ?_
    rintro _ ⟨x,rfl⟩ hx
    have hz : x = 0 := h.1 (show (p.comp i) x = (p.comp i) 0 from
      (LinearMap.mem_ker.mp hx).trans (map_zero _).symm)
    rw [hz,map_zero]
  · apply codisjoint_iff_le_sup.mpr
    intro y _
    obtain ⟨x,hx⟩ := h.2 (p y)
    refine Submodule.mem_sup.mpr ⟨i x,LinearMap.mem_range_self _ _,y-i x,?_,by abel⟩
    exact LinearMap.mem_ker.mpr (by rw [map_sub,show p (i x) = p y from hx,sub_self])

theorem corner_bijective (ha : Nontrivial A) (hc : ModuleIndecomposable R C)
    (i : A →ₗ[R] C) (p : C →ₗ[R] A) (h : IsUnit (p.comp i : Module.End R A)) :
    Function.Bijective i := by
  have hb := (Module.End.isUnit_iff _).mp h
  have hi : Function.Injective i := fun x y hxy => hb.1 (congrArg p hxy)
  refine ⟨hi,LinearMap.range_eq_top.mp ?_⟩
  have hd := complement i p hb
  rcases hc.2 _ _ hd with h0|hk
  · obtain ⟨x,hx⟩ := exists_ne (0 : A)
    exact (hx (hi (by rw [LinearMap.range_eq_bot.mp h0]; rfl))).elim
  · simpa only [hk, sup_bot_eq] using hd.sup_eq_top

/-- Cancel the top-left corner of an isomorphism by solving for its first input. -/
def cancel (e : (A × B) ≃ₗ[R] (C × D))
    (u : A ≃ₗ[R] C) (hu : ∀ a, (e (a,0)).1 = u a) : B ≃ₗ[R] D := by
  let x : B →ₗ[R] C := (LinearMap.fst R C D).comp
    (e.toLinearMap.comp (LinearMap.inr R A B))
  let s : B →ₗ[R] A := -(u.symm.toLinearMap.comp x)
  let t : B →ₗ[R] (C × D) := e.toLinearMap.comp (s.prod LinearMap.id)
  have he (a : A) (b : B) : (e (a,b)).1 = u a + x b := by
    change (e (a,b)).1 = u a + (e (0,b)).1
    rw [← hu]
    have h := e.map_add (a,0) (0,b)
    simpa using congrArg Prod.fst h
  have hzero (b : B) : (t b).1 = 0 := by
    change (e (s b,b)).1 = 0
    rw [he]
    change u (-u.symm (x b)) + x b = 0
    rw [map_neg,u.apply_symm_apply,neg_add_cancel]
  let q := (LinearMap.snd R C D).comp t
  apply LinearEquiv.ofBijective q
  constructor
  · intro b b' h
    have ht : t b = t b' := Prod.ext ((hzero b).trans (hzero b').symm) h
    exact congrArg Prod.snd (e.injective ht)
  · intro d
    obtain ⟨⟨a,b⟩,hab⟩ := e.surjective (0,d)
    have h : u a + x b = 0 := (he a b).symm.trans (congrArg Prod.fst hab)
    have hs : s b = a := by
      apply u.injective
      change u (-u.symm (x b)) = u a
      rw [map_neg,u.apply_symm_apply,eq_neg_of_add_eq_zero_left h]
    refine ⟨b,?_⟩
    change (e (s b,b)).2 = d
    rw [hs,hab]

end BGG.KrullSchmidt
