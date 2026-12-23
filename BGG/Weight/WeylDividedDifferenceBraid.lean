import BGG.Weight.WeylDividedDifferenceEndpoints
import BGG.Weight.WeylCoxeterPresentation
import BGG.Weight.DotBruhat
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-! The divided-difference braid relations for the actual Weyl group. -/

noncomputable section

namespace BGG.Center.WeylReflectionPolynomial

open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight CoxeterSystem WeylDimensionAlternant

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "A" => MvPolynomial Δ.support K
local notation "Φ" => rootSystem H
local notation "ℓ" => cartanPolynomialGenerator H Δ
local notation "D" => dividedDifferenceWord H Δ
local notation "T" => cartanWord H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "s" => weylSimple H Δ
local notation "π" => weylWord H Δ
local notation "σ" => RootPairing.weylGroupToPerm (rootSystem H)
local notation "len" => weylLength H Δ
local notation "rflct" => RootPairing.weylGroup.ofIdx (rootSystem H)
local instance rootIndexNeg : InvolutiveNeg H.root := (Φ).indexNeg

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

/-- Two positive roots giving the same reflection coincide in the actual reduced root system. -/
theorem positive_root_eq_of_reflection_eq {a b : H.root} (ha : Δ.IsPos a) (hb : Δ.IsPos b)
    (h : rflct a = rflct b) : a = b := by
  by_contra hab
  have hneg : (Φ).root a ≠ -(Φ).root b := by
    intro he
    have hindex : a = -b := by
      apply (Φ).root.injective
      change (Φ).root a = (Φ).root ((Φ).reflectionPerm b b)
      rw [(Φ).root_reflectionPerm,(Φ).reflection_apply_self]
      exact he
    exact ((RootPairing.Base.IsPos.neg_iff_not Δ b).mp (hindex ▸ ha)) hb
  have hi := RootPairing.IsReduced.linearIndependent (Φ) hab hneg
  have he := congrArg (fun w : W => w.val.weightEquiv ((Φ).root a)) h
  change (Φ).reflection a ((Φ).root a) = (Φ).reflection b ((Φ).root a) at he
  rw [(Φ).reflection_apply_self,(Φ).reflection_apply_root] at he
  let c : K := (Φ).pairing a b
  let x : H →ₗ[K] K := (Φ).root a
  let y : H →ₗ[K] K := (Φ).root b
  have hz : (2:K) • x + (-c) • y = 0 := by
    calc
      _ = (x - c • y) + x := by
        apply LinearMap.ext
        intro v
        simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
        ring
      _ = 0 := by
        have hxy : -x = x - c • y := he
        rw [← hxy,neg_add_cancel]
  rw [LinearIndependent.pair_iff] at hi
  exact two_ne_zero (hi 2 (-c) hz).1

/-- The first divided difference through a reduced prefix transports its root to the opposite endpoint. -/
theorem root_cartanWord_of_reduced_exchange (t : List Δ.support) (i j : Δ.support)
    (hr : WeylReduced H Δ (i::t)) (he : s i * π t = π t * s j) (h : H) :
    (Φ).root i (T t h) = (Φ).root j h := by
  let w := π t
  let a := σ w⁻¹ i
  have hlen : len (s i*w) = t.length+1 := hr
  have hl : len w < len (s i*w) := by
    have hh := weylLength_word_le H Δ t
    change len w ≤ t.length at hh
    rw [hlen]
    omega
  have hp : Δ.IsPos a := by
    by_contra hn
    have hd := (weylLength_reflection_mul_lt_iff H Δ w i (Δ.isPos_of_mem_support i.property)).mpr hn
    exact (not_lt_of_ge hl.le) hd
  have hre : rflct a = rflct j := by
    rw [show rflct a = w⁻¹ * s i * (w⁻¹)⁻¹ from weyl_reflection_conjugate H w⁻¹ i,
      inv_inv,mul_assoc,show s i*w = w*s j from he,← mul_assoc,inv_mul_cancel,one_mul]
    rfl
  have heq := positive_root_eq_of_reflection_eq H Δ hp (Δ.isPos_of_mem_support j.property) hre
  rw [root_cartanWord,show σ (π t)⁻¹ i = j.val from heq]

/-- The two endpoint corrections coincide when the alternating reduced words have the same Weyl product. -/
theorem alternating_dividedDifference_eq (i j : Δ.support) (n : ℕ)
    (hr₁ : WeylReduced H Δ (alternatingWord i j (n+2)))
    (hr₂ : WeylReduced H Δ (alternatingWord j i (n+2)))
    (he : π (alternatingWord i j (n+2)) = π (alternatingWord j i (n+2))) :
    D (alternatingWord i j (n+2)) = D (alternatingWord j i (n+2)) := by
  let a := alternatingWord i j (n+2)
  let b := alternatingWord j i (n+2)
  let t := alternatingWord i j (n+1)
  let u := alternatingWord j i (n+1)
  let k := if Even (n+1) then j else i
  let l := if Even (n+1) then i else j
  have ha : a = k::t := alternatingWord_succ' i j (n+1)
  have hb : b = l::u := alternatingWord_succ' j i (n+1)
  have hat : a = u++[j] := by simpa only [List.concat_eq_append] using alternatingWord_succ i j (n+1)
  have hbt : b = t++[i] := by simpa only [List.concat_eq_append] using alternatingWord_succ j i (n+1)
  change π a = π b at he
  have he₁ : s k * π t = π t * s i := by
    rw [← weylWord_cons,← ha,he,hbt,weylWord_append,weylWord_cons,weylWord_nil,mul_one]
  have he₂ : s l * π u = π u * s j := by
    rw [← weylWord_cons,← hb,← he,hat,weylWord_append,weylWord_cons,weylWord_nil,mul_one]
  have hk (h : H) : (Φ).root k (T t h) = (Φ).root i h :=
    root_cartanWord_of_reduced_exchange H Δ t k i (ha ▸ hr₁) he₁ h
  have hl (h : H) : (Φ).root l (T u h) = (Φ).root j h :=
    root_cartanWord_of_reduced_exchange H Δ u l j (hb ▸ hr₂) he₂ h
  have hlin (h : H) : ℓ (T a h) = ℓ (T b h) := by
    rw [← action_generator_word,← action_generator_word,he]
  apply LinearMap.ext
  intro p
  change D a p = D b p
  induction p using MvPolynomial.induction_on with
  | C r =>
    have ha₁ : D a 1 = 0 := dividedDifferenceWord_one H Δ a (by rw [ha]; exact List.cons_ne_nil _ _)
    have hb₁ : D b 1 = 0 := dividedDifferenceWord_one H Δ b (by rw [hb]; exact List.cons_ne_nil _ _)
    rw [show MvPolynomial.C r = r • (1:A) by rw [Algebra.smul_def,mul_one]; rfl,map_smul,map_smul,
      ha₁,hb₁]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p r hp =>
    have hx : ℓ (cartanBasis H Δ r) = MvPolynomial.X r := Basis.constr_basis (cartanBasis H Δ) K _ r
    rw [mul_comm,← hx]
    let h := cartanBasis H Δ r
    have ha' := alternating_dividedDifference_generator_mul H Δ i j n h p
    have hb' := alternating_dividedDifference_generator_mul H Δ j i n h p
    change D a (ℓ h * p) = ℓ (T a h)*D a p + (Φ).root k (T t h) • D t p + (Φ).root j h • D u p at ha'
    change D b (ℓ h * p) = ℓ (T b h)*D b p + (Φ).root l (T u h) • D u p + (Φ).root i h • D t p at hb'
    rw [ha',hb',hlin,hk,hl,hp]
    abel

/-- Actual polynomial divided differences obey every braid relation of the Weyl Coxeter system. -/
theorem dividedDifference_braid (i j : Δ.support) :
    D (braidWord (WeylCoxeterPresentation.matrix H Δ) i j) =
      D (braidWord (WeylCoxeterPresentation.matrix H Δ) j i) := by
  by_cases hij : i = j
  · subst j; rfl
  letI := Center.rootAutomorphism_finite (rootSystem H)
  let m := orderOf (s i*s j)
  have hm' : orderOf (s j*s i) = m := by simpa [m,mul_inv_rev] using orderOf_inv (s i*s j)
  have hmpos : 0 < m := orderOf_pos _
  have hmne : m ≠ 1 := by
    intro hm
    apply hij
    apply WeylCoxeterPresentation.simple_injective H Δ
    exact (mul_eq_one_iff_eq_inv.mp (orderOf_eq_one_iff.mp hm)).trans (weylSimple_inv H Δ j)
  obtain ⟨n,hn⟩ : ∃ n : ℕ, m = n+2 := ⟨m-2,by omega⟩
  change D (alternatingWord i j m) = D (alternatingWord j i (orderOf (s j*s i)))
  rw [hm',hn]
  apply alternating_dividedDifference_eq H Δ i j n
  · exact WeylDihedralReduced.alternating_reduced H Δ i j _ (hn ▸ le_rfl)
  · exact WeylDihedralReduced.alternating_reduced H Δ j i _ (by omega)
  · have hb := WeylCoxeterPresentation.actual_braid H Δ i j
    change π (alternatingWord i j m) = π (alternatingWord j i (orderOf (s j*s i))) at hb
    simpa only [hm',hn] using hb

end BGG.Center.WeylReflectionPolynomial
