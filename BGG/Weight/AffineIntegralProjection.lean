import BGG.Weight.AffineRootReflections
import BGG.Weight.RationalAffineRootWords

/-! The actual affine words through a Cartan weight project to its integral reflection group. -/
noncomputable section
namespace BGG.Weight
open Module LieAlgebra.IsKilling
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L]

/-- The concrete Cartan reflection is the actual generic affine root reflection. -/
theorem affineRootReflection_eq_rootAffineReflection (a : H.root) (n : ℤ) :
    affineRootReflection H a n = BGG.RootAffine.reflection (rootSystem H) a n := rfl

/-- Both genuine affine groups use exactly the same actual integer reflections. -/
theorem affineWeylGroup_eq_rootAffineGroup :
    affineWeylGroup H = BGG.RootAffine.group (rootSystem H) := rfl

/-- An affine root reflection through the weight is its finite reflection centered at that weight. -/
theorem point_reflection_centered_apply (ξ : H →ₗ[K] K) (a : H.root) (n : ℤ)
    (hξ : (rootSystem H).coroot' a ξ = (n : K)) (x : H →ₗ[K] K) :
    BGG.RootAffine.reflection (rootSystem H) a n x =
      (RootPairing.Equiv.reflection (rootSystem H) a).weightEquiv (x-ξ) + ξ := by
  have hf := (BGG.RootAffine.reflection_fixed_iff (rootSystem H) a n ξ).mpr hξ
  rw [BGG.RootAffine.reflection_apply] at hf ⊢
  change (rootSystem H).reflection a x + n • (rootSystem H).root a =
    (rootSystem H).reflection a (x-ξ) + ξ
  rw [map_sub]
  calc
    (rootSystem H).reflection a x + n • (rootSystem H).root a =
      (rootSystem H).reflection a x - (rootSystem H).reflection a ξ +
        ((rootSystem H).reflection a ξ + n • (rootSystem H).root a) := by abel
    _ = _ := by rw [hf]

/-- Every actual word in walls through the weight is centered at an element of its
actual integral reflection group. This is a word induction, not a stabilizer-generation assumption. -/
theorem point_reflectionWord_integral_projection (ξ : H →ₗ[K] K)
    (u : List (H.root × ℤ))
    (hu : ∀ a ∈ u, (rootSystem H).coroot' a.1 ξ = (a.2 : K)) :
    ∃ w ∈ integralReflectionGroup H ξ,
      ∀ x : H →ₗ[K] K, BGG.RootAffine.reflectionWord (rootSystem H) u x =
        w.weightEquiv (x-ξ) + ξ := by
  induction u with
  | nil =>
    refine ⟨1,(integralReflectionGroup H ξ).one_mem,?_⟩
    intro x
    change x = (x-ξ)+ξ
    abel
  | cons a u ih =>
    have ha := hu a (List.mem_cons_self)
    obtain ⟨w,hw,hwe⟩ := ih (fun b hb => hu b (List.mem_cons_of_mem a hb))
    let s := RootPairing.Equiv.reflection (rootSystem H) a.1
    have hs : s ∈ integralReflectionGroup H ξ := by
      apply Subgroup.subset_closure
      exact ⟨⟨a.1,⟨a.2,ha⟩⟩,rfl⟩
    refine ⟨s*w,(integralReflectionGroup H ξ).mul_mem hs hw,?_⟩
    intro x
    rw [BGG.RootAffine.reflectionWord_cons,Equiv.Perm.mul_apply,hwe,
      point_reflection_centered_apply H ξ a.1 a.2 ha,add_sub_cancel_right]
    rfl

/-- Comparing a genuine affine lift with an actual through-weight word recovers the
original finite Weyl automorphism inside the integral reflection group. -/
theorem integralReflectionGroup_mem_of_affineWord_lift (ξ : H →ₗ[K] K)
    (g : (rootSystem H).Aut) (u : List (H.root × ℤ))
    (hu : ∀ a ∈ u, (rootSystem H).coroot' a.1 ξ = (a.2 : K))
    (hlift : ∀ x : H →ₗ[K] K, BGG.RootAffine.reflectionWord (rootSystem H) u x =
      g.weightEquiv x + (ξ-g.weightEquiv ξ)) :
    g ∈ integralReflectionGroup H ξ := by
  obtain ⟨w,hw,hwe⟩ := point_reflectionWord_integral_projection H ξ u hu
  have he : g = w := by
    apply RootPairing.Equiv.weightHom_injective (rootSystem H)
    apply LinearEquiv.ext
    intro x
    change g.weightEquiv x = w.weightEquiv x
    have h := (hlift (x+ξ)).symm.trans (hwe (x+ξ))
    rw [map_add,add_sub_cancel_right] at h
    have h' : g.weightEquiv x + ξ = w.weightEquiv x + ξ := by
      convert h using 1 <;> abel
    exact add_right_cancel h'
  simpa only [he] using hw

end BGG.Weight
