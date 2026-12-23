import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.Weights.Basic

/-! Reflection of weights using locally nilpotent sl2 operators. -/
noncomputable section
namespace BGG.WeightReflection
open LieModule
variable {K L M A : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup A] [Module K A]

/-- The natural highest weight follows from one locally nilpotent lowering string. -/
theorem primitive_eq_nat_of_locallyNilpotent {h e f : L} {v : M} {a : K}
    {t : IsSl2Triple h e f} (P : t.HasPrimitiveVectorWith v a)
    (hv : ∃ n : ℕ, (toEnd K L M f ^ n) v = 0) : ∃ n : ℕ, a = (n : K) := by
  obtain ⟨n, hn0, hn1⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists P.ne_zero hv
  refine ⟨n, ?_⟩
  have he := P.lie_e_pow_succ_toEnd_f n
  rw [hn1, lie_zero, eq_comm, smul_eq_zero_iff_left hn0, mul_eq_zero, sub_eq_zero] at he
  exact he.resolve_left (Nat.cast_add_one_ne_zero n)

/-- Repeated application of a weight-shifting operator adds its weight repeatedly. -/
theorem pow_mem_shift (W : A → Submodule K M) (T : Module.End K M) (α : A)
    (hT : ∀ χ v, v ∈ W χ → T v ∈ W (χ+α))
    {χ : A} {v : M} (hv : v ∈ W χ) (n : ℕ) :
    (T^n) v ∈ W (χ+(n:K)•α) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    convert hT _ _ ih using 1 <;> simp [Nat.cast_add, add_smul, add_assoc]

/-- Raise a nonzero vector until the next raising operator kills it. -/
theorem exists_primitive_above (W : A → Submodule K M) (α : A)
    (ev : A →ₗ[K] K) (hα : ev α = 2) {h e f : L} (t : IsSl2Triple h e f)
    (hh : ∀ χ v, v ∈ W χ → ⁅h,v⁆ = ev χ • v)
    (he : ∀ χ v, v ∈ W χ → ⁅e,v⁆ ∈ W (χ+α))
    (heNil : ∀ v : M, ∃ n : ℕ, (toEnd K L M e ^ n) v = 0)
    {χ : A} {v : M} (hv : v ∈ W χ) (hv0 : v ≠ 0) :
    ∃ (n : ℕ) (w : M), w ∈ W (χ+(n:K)•α) ∧
      t.HasPrimitiveVectorWith w (ev χ + 2*(n:K)) := by
  obtain ⟨n, hn0, hn1⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 (heNil v)
  have hw := pow_mem_shift W (toEnd K L M e) α he hv n
  refine ⟨n, (toEnd K L M e ^ n) v, hw, ?_⟩
  refine ⟨hn0, ?_, ?_⟩
  · simpa only [map_add, map_smul, hα, smul_eq_mul, mul_comm] using hh _ _ hw
  · change (toEnd K L M e) ((toEnd K L M e ^ n) v) = 0
    simpa only [pow_succ', Module.End.mul_apply] using hn1

/-- Reflection of a nonnegative integral weight, without finite dimensionality. -/
theorem reflected_weight_of_nat (W : A → Submodule K M) (α : A)
    (ev : A →ₗ[K] K) (hα : ev α = 2) {h e f : L} (t : IsSl2Triple h e f)
    (hh : ∀ χ v, v ∈ W χ → ⁅h,v⁆ = ev χ • v)
    (he : ∀ χ v, v ∈ W χ → ⁅e,v⁆ ∈ W (χ+α))
    (hf : ∀ χ v, v ∈ W χ → ⁅f,v⁆ ∈ W (χ-α))
    (heNil : ∀ v : M, ∃ n : ℕ, (toEnd K L M e ^ n) v = 0)
    (hfNil : ∀ v : M, ∃ n : ℕ, (toEnd K L M f ^ n) v = 0)
    {χ : A} {v : M} (hv : v ∈ W χ) (hv0 : v ≠ 0)
    {m : ℕ} (hm : ev χ = (m:K)) : ∃ w : M, w ≠ 0 ∧ w ∈ W (χ-ev χ•α) := by
  obtain ⟨n,w,hw,hP⟩ := exists_primitive_above W α ev hα t hh he heNil hv hv0
  obtain ⟨r,hr⟩ := primitive_eq_nat_of_locallyNilpotent hP (hfNil w)
  have hrn : r = m + 2*n := by
    apply Nat.cast_injective (R := K)
    simpa only [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hr.symm
  have hbound : m+n ≤ r := by omega
  refine ⟨(toEnd K L M f ^ (m+n)) w, hP.pow_toEnd_f_ne_zero_of_eq_nat hr hbound, ?_⟩
  have hs := pow_mem_shift W (toEnd K L M f) (-α)
    (fun μ u hu => by simpa only [sub_eq_add_neg, toEnd_apply_apply] using hf μ u hu) hw (m+n)
  have hwt : (χ+(n:K)•α)+((m+n:ℕ):K)•(-α) = χ-ev χ•α := by
    rw [hm, Nat.cast_add, smul_neg, add_smul]
    abel
  rwa [hwt] at hs

/-- Every nonzero weight in an integrable sl2 representation has integral coroot value. -/
theorem weight_value_integral (W : A → Submodule K M) (α : A)
    (ev : A →ₗ[K] K) (hα : ev α = 2) {h e f : L} (t : IsSl2Triple h e f)
    (hh : ∀ χ v, v ∈ W χ → ⁅h,v⁆ = ev χ • v)
    (he : ∀ χ v, v ∈ W χ → ⁅e,v⁆ ∈ W (χ+α))
    (heNil : ∀ v : M, ∃ n : ℕ, (toEnd K L M e ^ n) v = 0)
    (hfNil : ∀ v : M, ∃ n : ℕ, (toEnd K L M f ^ n) v = 0)
    {χ : A} {v : M} (hv : v ∈ W χ) (hv0 : v ≠ 0) :
    ∃ z : ℤ, ev χ = (z : K) := by
  obtain ⟨n,w,hw,hP⟩ := exists_primitive_above W α ev hα t hh he heNil hv hv0
  obtain ⟨r,hr⟩ := primitive_eq_nat_of_locallyNilpotent hP (hfNil w)
  refine ⟨(r:ℤ)-2*(n:ℤ), ?_⟩
  push_cast
  exact eq_sub_iff_add_eq.mpr hr

/-- Local nilpotence of both simple operators reflects every ordinary weight.
This argument does not presuppose a finite-dimensional representation. -/
theorem reflected_weight (W : A → Submodule K M) (α : A)
    (ev : A →ₗ[K] K) (hα : ev α = 2) {h e f : L} (t : IsSl2Triple h e f)
    (hh : ∀ χ v, v ∈ W χ → ⁅h,v⁆ = ev χ • v)
    (he : ∀ χ v, v ∈ W χ → ⁅e,v⁆ ∈ W (χ+α))
    (hf : ∀ χ v, v ∈ W χ → ⁅f,v⁆ ∈ W (χ-α))
    (heNil : ∀ v : M, ∃ n : ℕ, (toEnd K L M e ^ n) v = 0)
    (hfNil : ∀ v : M, ∃ n : ℕ, (toEnd K L M f ^ n) v = 0)
    {χ : A} {v : M} (hv : v ∈ W χ) (hv0 : v ≠ 0) :
    ∃ w : M, w ≠ 0 ∧ w ∈ W (χ-ev χ•α) := by
  obtain ⟨z,hz⟩ := weight_value_integral W α ev hα t hh he heNil hfNil hv hv0
  by_cases hpos : 0 ≤ z
  · have hm : ev χ = (z.toNat : K) := by
      rw [hz, ← Int.toNat_of_nonneg hpos]
      norm_cast
    exact reflected_weight_of_nat W α ev hα t hh he hf heNil hfNil hv hv0 hm
  · have hm : (-ev) χ = ((-z).toNat : K) := by
      rw [LinearMap.neg_apply, hz, ← Int.cast_neg, ← Int.toNat_of_nonneg (show 0 ≤ -z by omega)]
      norm_cast
    have ha : (-ev) (-α) = 2 := by simp [hα]
    have hh' : ∀ μ v, v ∈ W μ → ⁅-h,v⁆ = (-ev) μ • v := by
      intro μ v hv
      rw [neg_lie, hh μ v hv, LinearMap.neg_apply, neg_smul]
    obtain ⟨w,hw0,hw⟩ := reflected_weight_of_nat W (-α) (-ev) ha t.symm hh'
      (fun μ v hv => by simpa only [sub_eq_add_neg] using hf μ v hv)
      (fun μ v hv => by simpa only [sub_neg_eq_add] using he μ v hv)
      hfNil heNil hv hv0 hm
    refine ⟨w,hw0,?_⟩
    simpa only [LinearMap.neg_apply, neg_smul, smul_neg, neg_neg] using hw

end BGG.WeightReflection



