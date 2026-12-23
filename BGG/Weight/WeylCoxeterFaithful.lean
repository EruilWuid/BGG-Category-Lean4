import BGG.Weight.WeylCoxeterFaithfulOfJointPrefix
import BGG.Weight.WeylDihedralDescent
import BGG.Center.DotOrbit

noncomputable section
namespace BGG.WeylCoxeterPresentation
open LieAlgebra.IsKilling BGG.Weight
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

private theorem initial_descent (i : Δ.support) (a : List Δ.support)
    (h : WeylReduced H Δ (i::a)) :
    weylLength H Δ (weylSimple H Δ i * weylWord H Δ (i::a)) <
      weylLength H Δ (weylWord H Δ (i::a)) := by
  have ht := weylReduced_tail H Δ h
  change weylLength H Δ (weylWord H Δ a) = a.length at ht
  rw [show weylLength H Δ (weylWord H Δ (i::a)) = a.length+1 from h,
    weylWord_cons, ← mul_assoc, weylSimple_mul_self, one_mul, ht]
  omega

theorem actual_jointPrefix : JointPrefix H Δ := by
  classical
  intro i j a b _ ha hb he
  let w := weylWord H Δ (i::a)
  have hi := initial_descent H Δ i a ha
  have hj := initial_descent H Δ j b hb
  rw [← he] at hj
  let P := (CoxeterSystem.braidWord (matrix H Δ) j i).reverse
  let Q := (CoxeterSystem.braidWord (matrix H Δ) i j).reverse
  have hPQ : weylWord H Δ P = weylWord H Δ Q := by
    simp only [P,Q,weylWord_reverse,actual_braid H Δ j i]
  have hlen : P.length = Q.length := by
    simp only [P,Q,List.length_reverse,CoxeterSystem.braidWord,CoxeterSystem.length_alternatingWord]
    exact (matrix H Δ).symmetric j i
  have hr : WeylReduced H Δ P := by
    have h := WeylDihedralReduced.alternating_reduced H Δ j i _ (le_refl _)
    simpa only [P,WeylReduced,weylWord_reverse,weylLength_inv,List.length_reverse,
      CoxeterSystem.braidWord,matrix] using h
  have hl := WeylDihedralDescent.prefix_removal H Δ j i w hj hi P (by
    intro k hk
    apply WeylDihedralReduced.alternating_letters H Δ _ 
    simpa only [P,List.mem_reverse] using hk) hr
  obtain ⟨t,ht,hw⟩ := exists_weylReduced H Δ ((weylWord H Δ P)⁻¹*w)
  have hwP : weylWord H Δ (P++t) = w := by rw [weylWord_append,hw,mul_inv_cancel_left]
  have hwQ : weylWord H Δ (Q++t) = w := by rwa [weylWord_append,← hPQ,← weylWord_append]
  have hrt : weylLength H Δ ((weylWord H Δ P)⁻¹*w) = t.length := hw ▸ ht
  have hP : WeylReduced H Δ (P++t) := by
    change weylLength H Δ (weylWord H Δ (P++t)) = (P++t).length
    rw [hwP,List.length_append]; omega
  have hQ : WeylReduced H Δ (Q++t) := by
    change weylLength H Δ (weylWord H Δ (Q++t)) = (Q++t).length
    rw [hwQ,List.length_append,← hlen]; omega
  letI := Center.rootAutomorphism_finite (rootSystem H)
  have head (k l : Δ.support) : ∃ r : List Δ.support,
      (CoxeterSystem.braidWord (matrix H Δ) k l).reverse ++ t = l::r := by
    have hm : 0 < matrix H Δ k l := orderOf_pos _
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    simp [CoxeterSystem.braidWord,hm,CoxeterSystem.alternatingWord_succ,List.concat_eq_append]
  obtain ⟨p,hp⟩ := head j i
  obtain ⟨q,hq⟩ := head i j
  exact ⟨p,q,t,hp.symm,hq.symm,hp ▸ hP,hq ▸ hQ,hp ▸ hwP,hq ▸ hwQ.trans he⟩

theorem toWeyl_injective : Function.Injective (toWeyl H Δ) :=
  toWeyl_injective_of_jointPrefix H Δ (actual_jointPrefix H Δ)

def weylEquiv : (matrix H Δ).Group ≃* (rootSystem H).weylGroup :=
  MulEquiv.ofBijective (toWeyl H Δ) ⟨toWeyl_injective H Δ,toWeyl_surjective H Δ⟩

end BGG.WeylCoxeterPresentation
