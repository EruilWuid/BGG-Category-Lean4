import BGG.Weight.WeylDihedralReduced
import BGG.Weight.IntegralRootBase
import BGG.Weight.DotBruhat

noncomputable section
namespace BGG.WeylDihedralDescent
open Module LieAlgebra.IsKilling BGG.Weight
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
-- Root vectors are taken from the given root system.
-- Weyl actions on root indices are the actual permutations.
local notation "π" => weylWord H Δ
local notation "s" => weylSimple H Δ
local notation "ℓ" => weylLength H Δ

def plane (i j : Δ.support) : (H →ₗ[K] K) →ₗ[K] (H →ₗ[K] K) :=
  Δ.toWeightBasis.constr K (fun k => if k=i ∨ k=j then ((rootSystem H).root) k else 0)

theorem plane_simple (i j k : Δ.support) :
    plane H Δ i j (((rootSystem H).root) k) = if k=i ∨ k=j then ((rootSystem H).root) k else 0 := by
  unfold plane
  nth_rw 1 [← Δ.toWeightBasis_apply k]
  rw [Basis.constr_basis]

theorem plane_word (i j : Δ.support) (a : List Δ.support) (ha : ∀ k ∈ a, k=i ∨ k=j)
    (k : Δ.support) (hk : k=i ∨ k=j) :
    plane H Δ i j (((rootSystem H).root) ((RootPairing.weylGroupToPerm (rootSystem H)) (π a) k)) = ((rootSystem H).root) ((RootPairing.weylGroupToPerm (rootSystem H)) (π a) k) := by
  induction a with
  | nil =>
    change plane H Δ i j ((rootSystem H).root k) = (rootSystem H).root k
    exact (plane_simple H Δ i j k).trans (if_pos hk)
  | cons l a ih =>
    have hl := ha l List.mem_cons_self
    have ht := ih (fun z hz => ha z (List.mem_cons_of_mem _ hz))
    change plane H Δ i j (((rootSystem H).root) ((rootSystem H).reflectionPerm l ((RootPairing.weylGroupToPerm (rootSystem H)) (π a) k))) = _
    change _ = ((rootSystem H).root) ((rootSystem H).reflectionPerm l ((RootPairing.weylGroupToPerm (rootSystem H)) (π a) k))
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root, map_sub, map_smul,
      ht, plane_simple, if_pos hl]

theorem inverse_negative (i j : Δ.support) (w : (rootSystem H).weylGroup)
    (hi : ¬ Δ.IsPos ((RootPairing.weylGroupToPerm (rootSystem H)) w⁻¹ i)) (hj : ¬ Δ.IsPos ((RootPairing.weylGroupToPerm (rootSystem H)) w⁻¹ j)) (k : H.root)
    (hp : Δ.IsPos k) (hk : plane H Δ i j (((rootSystem H).root) k) = ((rootSystem H).root) k) : ¬ Δ.IsPos ((RootPairing.weylGroupToPerm (rootSystem H)) w⁻¹ k) := by
  let f := (rationalRootHeight H Δ).comp
    ((w⁻¹).val.weightEquiv.toLinearMap.toAddMonoidHom.comp (plane H Δ i j).toAddMonoidHom)
  have hf (l : Δ.support) : f (((rootSystem H).root) l) ≤ 0 := by
    change rationalRootHeight H Δ (w⁻¹ • plane H Δ i j (((rootSystem H).root) l)) ≤ 0
    rw [plane_simple]
    split_ifs with h
    · rw [RootPairing.weylGroup_apply_root, rationalRootHeight_root]
      rcases h with rfl | rfl
      · exact_mod_cast le_of_not_gt hi
      · exact_mod_cast le_of_not_gt hj
    · simp
  have hall : f (((rootSystem H).root) k) ≤ 0 := by
    apply hp.induction_on_add
    · exact fun l hl => hf ⟨l,hl⟩
    · intro l m r hr h hm
      rw [hr,map_add]
      exact add_nonpos h (hf ⟨m,hm⟩)
  change rationalRootHeight H Δ (w⁻¹ • plane H Δ i j (((rootSystem H).root) k)) ≤ 0 at hall
  rw [hk,RootPairing.weylGroup_apply_root,rationalRootHeight_root] at hall
  change ¬ 0 < Δ.height ((RootPairing.weylGroupToPerm (rootSystem H)) w⁻¹ k)
  exact not_lt.mpr (by exact_mod_cast hall)

theorem prefix_removal (i j : Δ.support) (w : (rootSystem H).weylGroup)
    (hi : ℓ (s i*w) < ℓ w) (hj : ℓ (s j*w) < ℓ w)
    (a : List Δ.support) (ha : ∀ k ∈ a, k=i ∨ k=j) (hr : WeylReduced H Δ a) :
    ℓ ((π a)⁻¹*w) + a.length = ℓ w := by
  have hneg (k : Δ.support) (hk : k=i ∨ k=j) : ¬ Δ.IsPos ((RootPairing.weylGroupToPerm (rootSystem H)) w⁻¹ k) := by
    apply (weylLength_reflection_mul_lt_iff H Δ w k (Δ.isPos_of_mem_support k.property)).mp
    rcases hk with rfl | rfl <;> assumption
  induction a using List.reverseRecOn with
  | nil => simpa
  | append_singleton a k ih =>
    let p := π a
    have he : π (a ++ [k]) = p*s k := by simp [p]
    have hlen : ℓ (p*s k) = a.length+1 := by simpa only [← he,List.length_append,List.length_singleton] using (show ℓ (π (a ++ [k])) = (a ++ [k]).length from hr)
    have hle : ℓ p ≤ a.length := weylLength_word_le H Δ a
    have hstep := weylLength_mul_simple H Δ p k
    have ha' : ∀ z ∈ a, z=i ∨ z=j := fun z hz => ha z (List.mem_append_left _ hz)
    have hk := ha k (by simp)
    have hprev := ih ha' (show WeylReduced H Δ a from (show ℓ p = a.length by omega))
    have hpos : Δ.IsPos ((RootPairing.weylGroupToPerm (rootSystem H)) p k) := by
      by_contra hn
      have := weylLength_mul_simple_lt_of_not_isPos H Δ p k hn
      omega
    have hn := inverse_negative H Δ i j w (hneg i (Or.inl rfl)) (hneg j (Or.inr rfl))
      ((RootPairing.weylGroupToPerm (rootSystem H)) p k) hpos (plane_word H Δ i j a ha' k hk)
    have hd : ℓ (s k*(p⁻¹*w)) < ℓ (p⁻¹*w) := by
      apply (weylLength_reflection_mul_lt_iff H Δ (p⁻¹*w) k (Δ.isPos_of_mem_support k.property)).mpr
      simpa only [mul_inv_rev,inv_inv,map_mul,Equiv.Perm.mul_apply] using hn
    have hpm := weylLength_simple_mul H Δ (p⁻¹*w) k
    rw [he,mul_inv_rev,weylSimple_inv,mul_assoc,List.length_append,List.length_singleton]
    change ℓ (p⁻¹*w) + a.length = ℓ w at hprev
    omega

theorem alternating_prefix (i j : Δ.support) (w : (rootSystem H).weylGroup)
    (hi : ℓ (s i*w) < ℓ w) (hj : ℓ (s j*w) < ℓ w)
    (n : ℕ) (hn : n ≤ orderOf (s i*s j)) :
    ∃ b : List Δ.support,
      WeylReduced H Δ (CoxeterSystem.alternatingWord i j n ++ b) ∧
      π (CoxeterSystem.alternatingWord i j n ++ b) = w := by
  let a := CoxeterSystem.alternatingWord i j n
  have hr := WeylDihedralReduced.alternating_reduced H Δ i j n hn
  have hc := prefix_removal H Δ i j w hi hj a
    (fun k hk => WeylDihedralReduced.alternating_letters H Δ n hk) hr
  obtain ⟨b,hb,he⟩ := exists_weylReduced H Δ ((π a)⁻¹*w)
  have h : π (a++b) = w := by rw [weylWord_append, he, mul_inv_cancel_left]
  refine ⟨b,?_,h⟩
  change ℓ (π (a++b)) = (a++b).length
  change ℓ (π b) = b.length at hb
  rw [he] at hb
  rw [h,List.length_append]
  omega

theorem joint_descent_braid_prefix (i j : Δ.support) (w : (rootSystem H).weylGroup)
    (hi : ℓ (s i*w) < ℓ w) (hj : ℓ (s j*w) < ℓ w) :
    let m := orderOf (s i*s j)
    ∃ b : List Δ.support,
      (WeylReduced H Δ (CoxeterSystem.alternatingWord i j m ++ b) ∧
       π (CoxeterSystem.alternatingWord i j m ++ b) = w) ∧
      (WeylReduced H Δ (CoxeterSystem.alternatingWord j i m ++ b) ∧
       π (CoxeterSystem.alternatingWord j i m ++ b) = w) := by
  let m := orderOf (s i*s j)
  let a := CoxeterSystem.alternatingWord i j m
  let c := CoxeterSystem.alternatingWord j i m
  have hm : orderOf (s j*s i) = m := by simpa [m,mul_inv_rev] using orderOf_inv (s i*s j)
  have he : π a = π c := by
    have h := WeylCoxeterPresentation.actual_braid H Δ i j
    change π a = π (CoxeterSystem.alternatingWord j i (orderOf (s j*s i))) at h
    simpa only [hm] using h
  obtain ⟨b,hr,hb⟩ := alternating_prefix H Δ i j w hi hj m le_rfl
  refine ⟨b,⟨hr,hb⟩,?_,?_⟩
  · change ℓ (π (c++b)) = (c++b).length
    change ℓ (π (a++b)) = (a++b).length at hr
    simpa only [weylWord_append, he, List.length_append, a, c, CoxeterSystem.length_alternatingWord] using hr
  · change π (c++b) = w
    change π (a++b) = w at hb
    simpa only [weylWord_append,he] using hb

end BGG.WeylDihedralDescent
