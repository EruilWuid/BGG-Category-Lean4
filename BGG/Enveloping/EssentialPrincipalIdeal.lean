import BGG.Enveloping.NoetherianIntersection

/-! Humphreys §4.1 for a right regular element of a left noetherian ring.
The ring may have other zero divisors. -/
set_option Elab.async false
namespace BGG.Enveloping
variable {R : Type*} [Ring R] [IsNoetherianRing R]

theorem principal_essential (x : R) (hx : Function.Injective (fun y : R => y * x))
    (J : Submodule R R) (hJ : J ≠ ⊥) :
    Submodule.span R {x} ⊓ J ≠ ⊥ := by
  intro hi
  let f : J × R →ₗ[R] R :=
    { toFun := fun p => p.1.val + p.2 * x
      map_add' := by intro a b; simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,add_mul]; abel
      map_smul' := by intro c a; simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,
        smul_eq_mul,mul_add,mul_assoc,RingHom.id_apply] }
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,b⟩ h
    change a.val + b*x = 0 at h
    have hb : b*x ∈ Submodule.span R {x} ⊓ J :=
      ⟨Submodule.mem_span_singleton.mpr ⟨b,rfl⟩,by
        rw [eq_neg_of_add_eq_zero_right h]
        exact J.neg_mem a.property⟩
    rw [hi] at hb
    have hb0 : b = 0 := hx ((show b*x = 0 from hb).trans (zero_mul x).symm)
    have ha0 : a.val = 0 := by simpa only [hb0,zero_mul,add_zero] using h
    exact Prod.ext (Subtype.ext ha0) hb0
  have ht := IsNoetherian.subsingleton_of_injective hf
  exact hJ (eq_bot_iff.mpr (fun z hz => congrArg Subtype.val (ht.elim (⟨z,hz⟩ : J) 0)))

end BGG.Enveloping
