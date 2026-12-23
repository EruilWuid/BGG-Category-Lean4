import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Basic

/-! Nonzero left ideals in a left Noetherian domain have nonzero intersection. -/
noncomputable section
namespace BGG.Enveloping
variable {R : Type*} [Ring R] [IsDomain R] [IsNoetherianRing R]

/-- No two nonzero left submodules of the regular module can be disjoint. -/
theorem left_submodule_inf_ne_bot (I J : Submodule R R) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    I ⊓ J ≠ ⊥ := by
  classical
  intro hinf
  obtain ⟨a,ha,ha0⟩ := (Submodule.ne_bot_iff I).mp hI
  obtain ⟨b,hb,hb0⟩ := (Submodule.ne_bot_iff J).mp hJ
  let f : R × R →ₗ[R] R := {
    toFun := fun x => x.1*a+x.2*b
    map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add,add_mul]; abel
    map_smul' := by intro c x; simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_add,mul_assoc,RingHom.id_apply] }
  have hf : Function.Injective f := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro x hx
    change x.1*a+x.2*b=0 at hx
    have hxI : x.1*a ∈ I := I.smul_mem x.1 ha
    have hxJ : x.1*a ∈ J := by
      rw [eq_neg_of_add_eq_zero_left hx]
      exact J.neg_mem (J.smul_mem x.2 hb)
    have hza : x.1*a=0 := by
      have hh : x.1*a ∈ I ⊓ J := ⟨hxI,hxJ⟩
      rw [hinf] at hh
      exact hh
    have hx1 : x.1=0 := (mul_eq_zero.mp hza).resolve_right ha0
    have hzb : x.2*b=0 := by simpa only [hx1,zero_mul,zero_add] using hx
    have hx2 : x.2=0 := (mul_eq_zero.mp hzb).resolve_right hb0
    exact Prod.ext hx1 hx2))
  have hs : Subsingleton R := IsNoetherian.subsingleton_of_injective hf
  exact one_ne_zero (hs.elim 1 0)

/-- Every pair of nonzero elements has a nonzero common left multiple. -/
theorem exists_nonzero_common_left_multiple (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (x y : R), x*a=y*b ∧ x*a ≠ 0 := by
  let I := Submodule.span R ({a} : Set R)
  let J := Submodule.span R ({b} : Set R)
  have hI : I ≠ ⊥ := by intro he; have hm : a ∈ I := Submodule.subset_span (by simp); rw [he] at hm; exact ha hm
  have hJ : J ≠ ⊥ := by intro he; have hm : b ∈ J := Submodule.subset_span (by simp); rw [he] at hm; exact hb hm
  obtain ⟨z,hz,hz0⟩ := (Submodule.ne_bot_iff _).mp (left_submodule_inf_ne_bot I J hI hJ)
  obtain ⟨x,hx⟩ := Submodule.mem_span_singleton.mp hz.1
  obtain ⟨y,hy⟩ := Submodule.mem_span_singleton.mp hz.2
  exact ⟨x,y,hx.trans hy.symm,by simpa only [← hx,smul_eq_mul] using hz0⟩

end BGG.Enveloping
