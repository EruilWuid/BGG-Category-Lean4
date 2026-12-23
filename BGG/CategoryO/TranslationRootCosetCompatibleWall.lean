import BGG.CategoryO.TranslationRootCosetSingleWall
import BGG.Verma.RootWallDensity

/-! Every simple integral wall admits an actual compatible single-wall target. -/

noncomputable section

namespace BGG.TranslationRootCosetSingleWall

open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open Weight Weight.RationalIntegralSubsystem Verma.FiniteSimpleRationalNorm TranslationRootCosetFacet
open scoped Classical BigOperators

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

section Denominators

/-- Simultaneously clear the denominators of a finite family of rational numbers. -/
theorem exists_integral_scale {I : Type*} [Fintype I] (q : I → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ z : ℤ, (D : ℚ)*q i = (z : ℚ) := by
  let D := ∏ i, (q i).den
  have hD : 0 < D := Finset.prod_pos (fun i _ => (q i).den_pos)
  refine ⟨D,hD,?_⟩
  intro i
  obtain ⟨n,hn⟩ : (q i).den ∣ D :=
    Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  have hq : (q i).den * q i = ((q i).num : ℚ) := by
    rw [mul_comm]
    exact (eq_div_iff (by exact_mod_cast (q i).den_ne_zero)).mp (q i).num_div_den.symm
  refine ⟨(n : ℤ)*(q i).num,?_⟩
  rw [Int.cast_mul,Int.cast_natCast,hn,Nat.cast_mul,mul_comm (↑((q i).den) : ℚ) (n:ℚ),mul_assoc,hq]

end Denominators

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "Φ" => rootSystem H
local notation "ρ" => Center.rho H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

/-- Each genuine coroot takes the value one on some actual ambient integral weight. -/
theorem exists_weight_value_one (a : H.root) :
    ∃ η : H →ₗ[K] K, Center.IntegralWeight H Δ η ∧ η ((Φ).coroot a)=1 := by
  obtain ⟨w,i,hi⟩ := Verma.exists_weyl_simple_root H Δ a
  let x (j : Δ.support) : K := if j=i then 1 else 0
  let ν := Verma.weightOfCoordinates H Δ x
  have hν (j : Δ.support) : ν ((generatorBasis H Δ).h' j) = x j := by
    simpa only [ν,Center.weightCoordinates,Center.cartanBasis_apply] using
      congrFun (Verma.weightCoordinates_weightOfCoordinates H Δ x) j
  have hνint : Center.IntegralWeight H Δ ν := by
    intro j
    rw [hν]
    by_cases h : j=i
    · exact ⟨1,by simp [x,h]⟩
    · exact ⟨0,by simp [x,h]⟩
  refine ⟨w • ν,(Center.integralWeight_weyl_iff H Δ w ν).mpr hνint,?_⟩
  have hc := w.val.coroot'_weightEquiv i ν
  change (w.val.weightEquiv ν) ((Φ).coroot (w.val.indexEquiv i)) = ν ((Φ).coroot i) at hc
  rw [← hi]
  change (w.val.weightEquiv ν) ((Φ).coroot (w.val.indexEquiv i)) = 1
  rw [hc,show (Φ).coroot i = (generatorBasis H Δ).h' i from (Subtype.ext (generatorBasis_h H Δ i)).symm,hν]
  simp [x]

/-- An integral linear combination of ambient integral weights is integral. -/
theorem integralWeight_int_combination (ν ξ : H →ₗ[K] K) (a b : ℤ)
    (hν : Center.IntegralWeight H Δ ν) (hξ : Center.IntegralWeight H Δ ξ) :
    Center.IntegralWeight H Δ ((a:K) • ν + (b:K) • ξ) := by
  intro j
  obtain ⟨x,hx⟩ := hν j
  obtain ⟨y,hy⟩ := hξ j
  exact ⟨a*x+b*y,by simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hx,hy,Int.cast_add,Int.cast_mul]⟩

/-- Every simple relative wall of a regular source has a compatible target on that
wall and on no other simple relative wall. -/
theorem exists_compatible_target (lam : H →ₗ[K] K) (C : (system H (lam+ρ)).Base)
    (hreg : ∀ j : C.support, ∃ n : ℕ, 0<n ∧
      (lam+ρ) ((Φ).coroot j.val.val) = (n:K)) (i : C.support) :
    ∃ mu : H →ₗ[K] K, Center.IntegralWeight H Δ (mu-lam) ∧ InFace H Δ lam mu C ∧
      (mu+ρ) ((Φ).coroot i.val.val) = 0 ∧
      ∀ j : C.support, (mu+ρ) ((Φ).coroot j.val.val) = 0 → j=i := by
  let P := system H (lam+ρ)
  letI : P.toLinearMap.IsPerfPair := P.isPerfPair_toLinearMap
  let f := C.toCoweightBasis.constr ℚ (fun j => if j=i then (0:ℚ) else 1)
  let x := P.toLinearMap.toPerfPair.symm f
  let y := rootInclusion H (lam+ρ) x
  have hx (j : C.support) : P.coroot' j x = if j=i then 0 else 1 := by
    have hz := congrArg
      (fun g : _ →ₗ[ℚ] ℚ => g (P.coroot j)) (P.toLinearMap.toPerfPair.apply_symm_apply f)
    change P.coroot' j x = f (P.coroot j) at hz
    rw [hz,← C.toCoweightBasis_apply]
    exact C.toCoweightBasis.constr_basis ℚ _ j
  have hy (j : C.support) : y.val ((Φ).coroot j.val.val) = if j=i then (0:K) else 1 := by
    have hz := cast_coroot H y j.val.val
    rw [← coroot_eq H (lam+ρ) j.val x,hx] at hz
    by_cases h : j=i
    · simpa only [if_pos h,map_zero] using hz.symm
    · simpa only [if_neg h,map_one] using hz.symm
  obtain ⟨D,hD,hDy⟩ := exists_integral_scale (fun j : Δ.support => (rationalPairing H).coroot' j y)
  let z := (D:K) • y.val
  have hzint : Center.IntegralWeight H Δ z := by
    intro j
    obtain ⟨a,ha⟩ := hDy j
    have hd := congrArg (algebraMap ℚ K) ha
    rw [map_mul,map_natCast,map_intCast,cast_coroot] at hd
    have hc : (Φ).coroot j = (generatorBasis H Δ).h' j :=
      (Subtype.ext (generatorBasis_h H Δ j)).symm
    rw [hc] at hd
    exact ⟨a,hd⟩
  have hz (j : C.support) : z ((Φ).coroot j.val.val) = if j=i then (0:K) else (D:K) := by
    change (D:K)*y.val ((Φ).coroot j.val.val) = _
    rw [hy]
    split_ifs <;> simp
  obtain ⟨ν,hν,hνi⟩ := exists_weight_value_one H Δ i.val.val
  choose n hnpos hn using hreg
  have hνj (j : C.support) := Verma.integralWeight_coroot H Δ ν hν j.val.val
  choose k hk using hνj
  let m := (∑ j : C.support, (n i)*(k j).natAbs)+1
  let δ := (-((n i : ℕ):ℤ) : K) • ν + ((m:ℤ):K) • z
  let mu := lam+δ
  have hdiff : mu-lam = δ := by dsimp only [mu]; abel
  have hint : Center.IntegralWeight H Δ (mu-lam) := by
    rw [hdiff]
    simpa only [δ,Int.cast_neg] using
      integralWeight_int_combination H Δ ν z (-(n i:ℤ)) (m:ℤ) hν hzint
  have hshift : mu+ρ = (lam+ρ)+δ := by dsimp only [mu]; abel
  have hwall : (mu+ρ) ((Φ).coroot i.val.val) = 0 := by
    rw [hshift,LinearMap.add_apply,hn]
    change (n i:K) + ((-((n i : ℕ):ℤ) : K) * ν ((Φ).coroot i.val.val) +
      ((m:ℤ):K) * z ((Φ).coroot i.val.val)) = 0
    rw [hνi,hz,if_pos rfl]
    push_cast
    ring
  have hother (j : C.support) (hj : j≠i) :
      ∃ p : ℕ, 0<p ∧ (mu+ρ) ((Φ).coroot j.val.val) = (p:K) := by
    let a : ℤ := (n j:ℤ) - (n i:ℤ)*k j + (m:ℤ)*(D:ℤ)
    have hsum : (n i)*(k j).natAbs ≤ ∑ j : C.support, (n i)*(k j).natAbs :=
      Finset.single_le_sum (f := fun j => n i*(k j).natAbs) (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    have hks : k j ≤ ((k j).natAbs : ℤ) := Int.le_natAbs
    have hkprod := mul_le_mul_of_nonneg_left hks (Int.natCast_nonneg (n i))
    have hmprod : (n i:ℤ)*((k j).natAbs:ℤ) < (m:ℤ) := by
      exact_mod_cast (Nat.lt_succ_of_le hsum)
    have hdm : (m:ℤ) ≤ (m:ℤ)*(D:ℤ) := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ (D:ℤ) by exact_mod_cast hD) (Int.natCast_nonneg m))
    have hap : 0<a := by dsimp only [a]; omega
    have ha : (mu+ρ) ((Φ).coroot j.val.val) = (a:K) := by
      rw [hshift,LinearMap.add_apply,hn]
      change (n j:K) + ((-((n i : ℕ):ℤ) : K) * ν ((Φ).coroot j.val.val) +
        ((m:ℤ):K) * z ((Φ).coroot j.val.val)) = _
      rw [hk,hz,if_neg hj]
      dsimp only [a]
      push_cast
      ring
    exact ⟨a.toNat,by omega,ha.trans (by exact_mod_cast (Int.toNat_of_nonneg hap.le).symm)⟩
  refine ⟨mu,hint,⟨fun j => ⟨n j,hn j⟩,?_,?_⟩,hwall,?_⟩
  · intro j
    by_cases he : j=i
    · subst j
      exact ⟨0,by simpa using hwall⟩
    · obtain ⟨p,_,hp⟩ := hother j he
      exact ⟨p,hp⟩
  · intro j hzero
    exact False.elim ((Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hnpos j))) ((hn j).symm.trans hzero))
  · intro j hzero
    by_contra hne
    obtain ⟨p,hp,he⟩ := hother j hne
    exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)) (he.symm.trans hzero)

end BGG.TranslationRootCosetSingleWall

