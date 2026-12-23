import BGG.CategoryO.TranslationRootCosetFacet
import BGG.Jantzen.IntegralSubsystemLength
import BGG.Weight.RationalWeylFaceSign

/-! Specialization of integer coroot signs along a relative face closure. -/

noncomputable section

namespace BGG.TranslationRootCosetFaceSign

open LieAlgebra.IsKilling BGG.Lie.RootTriangular Weight
open Weight.RationalIntegralSubsystem Weight.RootCosetSubsystemDistance
open Weight.RootCosetSubsystemLift Weight.RootCosetRationalPart Weight.RationalWeylDistance
open Verma.FiniteSimpleRationalNorm TranslationRootCosetFacet

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam mu : H →ₗ[K] K)

local notation "ρ" => Center.rho H Δ
local notation "ξ" => lam + Center.rho H Δ
local notation "P" => system H (lam + Center.rho H Δ)

local instance integralFintype : Fintype {a : H.root // IntegralRoot H ξ a} := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

/-- Both shifted weights admit representatives in the same closed rational integral face. -/
theorem exists_rational_face (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (P).Base) (hf : InFace H Δ lam mu C) :
    ∃ x y, InFaceClosure (P) C x y ∧
      ∀ a : {a : H.root // IntegralRoot H ξ a},
        algebraMap ℚ K ((P).coroot' a x) = (lam+ρ) ((rootSystem H).coroot a.val) ∧
        algebraMap ℚ K ((P).coroot' a y) = (mu+ρ) ((rootSystem H).coroot a.val) := by
  obtain ⟨r,s,_,hdisp⟩ := exists_shifted_rationalParts H Δ lam mu h
  obtain ⟨x,hx⟩ := exists_subsystem_part H ξ r
  obtain ⟨y,hy⟩ := exists_subsystem_part H ξ s
  have hxcor (a : {a : H.root // IntegralRoot H ξ a}) :
      (P).coroot' a x = (rationalPairing H).coroot' a.val r := by
    rw [coroot_eq]
    exact (rational_coroot_eq H ξ r (rootInclusion H ξ x) hx a).symm
  have hycor (a : {a : H.root // IntegralRoot H ξ a}) :
      (P).coroot' a y = (rationalPairing H).coroot' a.val s := by
    rw [coroot_eq]
    exact (rational_coroot_eq H ξ s (rootInclusion H ξ y) hy a).symm
  have hF := rational_face H Δ lam mu C hf r s hdisp
  refine ⟨x,y,⟨fun i => (hxcor i.val).symm ▸ hF.1 i,
    fun i => (hycor i.val).symm ▸ hF.2.1 i,
    fun i hi => (hycor i.val).symm ▸ hF.2.2 i ((hxcor i.val) ▸ hi)⟩,?_⟩
  intro a
  constructor
  · rw [hxcor,cast_coroot]
    exact (coroot_eq_of_displacements H ξ r.val (fun g => (hdisp g).1) a.val a.property).symm
  · rw [hycor,cast_coroot]
    exact (coroot_eq_of_equal_displacements H ξ (mu+ρ) s.val
      (fun g => (hdisp g).2) a.val a.property).symm

/-- When a reflected source in the actual root coset has a positive integer coroot value,
the same coroot in the translated weight has a nonnegative integer value. -/
theorem specialize_positive_coroot (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (P).Base) (hf : InFace H Δ lam mu C)
    (g : rootCosetStabilizer H ξ) (a : H.root)
    (n : ℕ) (hn : 0 < n)
    (hs : (Center.dotAction H Δ g.val lam+ρ) ((rootSystem H).coroot a) = (n : K)) :
    ∃ m : ℕ, (Center.dotAction H Δ g.val mu+ρ) ((rootSystem H).coroot a) = (m : K) := by
  obtain ⟨x,y,hF,hpair⟩ := exists_rational_face H Δ lam mu h C hf
  let b : H.root := g.val.indexEquiv.symm a
  have hgb : g.val.indexEquiv b = a := g.val.indexEquiv.apply_symm_apply a
  have hsrc := Verma.shifted_coroot_dotAction H Δ g.val lam b
  have htgt := Verma.shifted_coroot_dotAction H Δ g.val mu b
  rw [hgb] at hsrc htgt
  let i : {a : H.root // IntegralRoot H ξ a} := ⟨b,⟨(n:ℤ),by rw [← hsrc,hs]; norm_cast⟩⟩
  have hx : (P).coroot' i x = (n : ℚ) := by
    apply FaithfulSMul.algebraMap_injective ℚ K
    rw [(hpair i).1,map_natCast]
    exact hsrc.symm.trans hs
  have hpos : C.IsPos i := by
    by_contra hb
    have hz := nonpos_on_negative (P) C hF.1 hb
    rw [hx] at hz
    exact (not_lt_of_ge hz) (Nat.cast_pos.mpr hn)
  have hy := nonneg_on_positive (P) C hF.2.1 hpos
  obtain ⟨z,hz⟩ := Verma.integralWeight_coroot H Δ (mu-lam) h b
  have hsum : (mu+ρ) ((rootSystem H).coroot b) = ((z + (n : ℤ) : ℤ) : K) := by
    have he : mu+ρ = (mu-lam)+(lam+ρ) := by abel
    rw [he,LinearMap.add_apply,hz,← hsrc,hs,Int.cast_add,Int.cast_natCast]
  have he : (P).coroot' i y = ((z + (n : ℤ) : ℤ) : ℚ) := by
    apply FaithfulSMul.algebraMap_injective ℚ K
    rw [(hpair i).2,map_intCast]
    exact hsum
  rw [he] at hy
  have hz0 : 0 ≤ z + (n : ℤ) := by exact_mod_cast hy
  refine ⟨(z+(n:ℤ)).toNat,?_⟩
  rw [htgt,hsum]
  exact_mod_cast (Int.toNat_of_nonneg hz0).symm

end BGG.TranslationRootCosetFaceSign

