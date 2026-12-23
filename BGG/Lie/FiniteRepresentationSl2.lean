import Mathlib.Algebra.Lie.Sl2
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-! Casimir identities for arbitrary representations of an sl2 triple. -/
noncomputable section
namespace BGG.FiniteRepresentationSl2
open LieModule
variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  {h e f : L} (t : IsSl2Triple h e f)
local notation "H" => toEnd K L M h
local notation "E" => toEnd K L M e
local notation "F" => toEnd K L M f

include t
omit [CharZero K] in
lemma relHE : H * E - E * H = 2 * E := by
  have hh := congrArg (toEnd K L M) t.lie_h_e_nsmul
  simpa only [LieHom.map_lie, map_add, map_nsmul, Ring.lie_def, two_nsmul, two_mul] using hh
omit [CharZero K] in
lemma relHF : H * F - F * H = -(2 * F) := by
  have hh := congrArg (toEnd K L M) t.lie_h_f_nsmul
  simpa only [LieHom.map_lie, map_add, map_neg, map_nsmul, Ring.lie_def, two_nsmul, two_mul] using hh
omit [CharZero K] in
lemma relEF : E * F - F * E = H := by
  have hh := congrArg (toEnd K L M) t.lie_e_f
  simpa only [LieHom.map_lie, map_add, Ring.lie_def] using hh

def casimir : Module.End K M := H ^ 2 + 2 * H + 4 * (F * E)

lemma casimir_commute_h : Commute (casimir (K := K) (M := M) (h := h) (e := e) (f := f)) H := by
  change (H ^ 2 + 2 * H + 4 * (F * E)) * H = H * (H ^ 2 + 2 * H + 4 * (F * E))
  linear_combination (norm := noncomm_ring) -4 * F * relHE (K := K) (M := M) t - 4 * relHF (K := K) (M := M) t * E

lemma casimir_commute_e : Commute (casimir (K := K) (M := M) (h := h) (e := e) (f := f)) E := by
  change (H ^ 2 + 2 * H + 4 * (F * E)) * E = E * (H ^ 2 + 2 * H + 4 * (F * E))
  linear_combination (norm := noncomm_ring) H * relHE (K := K) (M := M) t + relHE (K := K) (M := M) t * H - 4 * relEF (K := K) (M := M) t * E

lemma casimir_commute_f : Commute (casimir (K := K) (M := M) (h := h) (e := e) (f := f)) F := by
  change (H ^ 2 + 2 * H + 4 * (F * E)) * F = F * (H ^ 2 + 2 * H + 4 * (F * E))
  linear_combination (norm := noncomm_ring) H * relHF (K := K) (M := M) t + relHF (K := K) (M := M) t * H + 4 * F * relEF (K := K) (M := M) t
omit [CharZero K] in
lemma casimir_primitive {v : M} {μ : K} (P : t.HasPrimitiveVectorWith v μ) :
    casimir (K := K) (h := h) (e := e) (f := f) v = (μ * (μ + 2)) • v := by
  simp only [casimir, pow_two, LinearMap.add_apply, Module.End.mul_apply,
    toEnd_apply_apply, P.lie_h, P.lie_e, lie_smul, map_zero,
    Module.End.ofNat_apply, two_nsmul, smul_smul]
  simp only [← add_smul, add_zero]
  congr 1
  ring

lemma casimir_string {v : M} {μ : K} (P : t.HasPrimitiveVectorWith v μ) (n : ℕ) :
    casimir (K := K) (h := h) (e := e) (f := f) ((F ^ n) v) =
      (μ * (μ + 2)) • ((F ^ n) v) := by
  have hc := (casimir_commute_f (K := K) (M := M) t).pow_right n
  have he := LinearMap.congr_fun hc.eq v
  change casimir (K := K) (h := h) (e := e) (f := f) ((F ^ n) v) = (F ^ n) (casimir (K := K) (h := h) (e := e) (f := f) v) at he
  rw [he, casimir_primitive t P, map_smul]

/-- The lowering commutation identity does not require an ordinary h eigenvector. -/
lemma lie_h_pow_f (v : M) (n : ℕ) :
    ⁅h, (F ^ n) v⁆ = (F ^ n) ⁅h, v⁆ - (2 * (n : K)) • (F ^ n) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply, toEnd_apply_apply]
    rw [leibniz_lie, t.lie_lie_smul_f K, neg_lie, smul_lie, ih,
      lie_sub, lie_smul]
    simp only [Nat.cast_add, Nat.cast_one]
    module

/-- The raising-lowering identity on any vector killed by e, allowing generalized h weights. -/
lemma lie_e_pow_succ_f {v : M} (hv : ⁅e, v⁆ = 0) (n : ℕ) :
    ⁅e, (F ^ (n + 1)) v⁆ = ((n + 1 : ℕ) : K) •
      ((F ^ n) (⁅h, v⁆ - (n : K) • v)) := by
  induction n with
  | zero =>
    simp only [zero_add, pow_one, toEnd_apply_apply, pow_zero, Module.End.one_apply,
      Nat.cast_zero, Nat.cast_one, zero_smul, sub_zero, one_smul]
    rw [leibniz_lie, t.lie_e_f, hv, lie_zero, add_zero]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply, leibniz_lie, t.lie_e_f,
      lie_h_pow_f t v (n + 1), ih, lie_smul]
    simp only [map_sub, map_smul, lie_sub, lie_smul, Nat.cast_add, Nat.cast_one,
      pow_succ', Module.End.mul_apply, toEnd_apply_apply]
    module

/-- The top vector in a possible self-extension has no h-Jordan defect once its
lowering string terminates at the expected length. -/
lemma highest_lift_has_weight (n : ℕ) (v w : M)
    (hv : ⁅e, v⁆ = 0) (hw : ⁅e, w⁆ = 0)
    (hhv : ⁅h, v⁆ = (n : K) • v + w) (hhw : ⁅h, w⁆ = (n : K) • w)
    (hfv : (F ^ (n + 1)) v = 0) : ⁅h, v⁆ = (n : K) • v := by
  suffices w = 0 by simpa [this] using hhv
  by_contra hn
  have P : t.HasPrimitiveVectorWith w (n : K) := ⟨hn, hhw, hw⟩
  have he := lie_e_pow_succ_f (K := K) t hv n
  rw [hfv, lie_zero, hhv, add_sub_cancel_left] at he
  have hz : (F ^ n) w = 0 := (smul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)
  exact P.pow_toEnd_f_ne_zero_of_eq_nat rfl (le_refl n) hz

/-- A generalized highest-weight vector with the expected finite lowering length is
an ordinary highest-weight vector. No semisimplicity assumption is used. -/
lemma highest_generalized_has_weight (n k : ℕ) (v : M)
    (hv : ⁅e, v⁆ = 0)
    (hgen : ((H - (n : K) • (1 : Module.End K M)) ^ k) v = 0)
    (hfv : (F ^ (n + 1)) v = 0) : ⁅h, v⁆ = (n : K) • v := by
  induction k generalizing v with
  | zero =>
    have hv0 : v = 0 := by simpa using hgen
    simp [hv0]
  | succ k ih =>
    let D : Module.End K M := H - (n : K) • (1 : Module.End K M)
    let w : M := D v
    have hwdef : w = ⁅h, v⁆ - (n : K) • v := rfl
    have hw : ⁅e, w⁆ = 0 := by
      rw [hwdef, lie_sub, lie_smul, leibniz_lie, ← lie_skew e h,
        t.lie_h_e_smul K, neg_lie, smul_lie, hv, lie_zero]
      simp
    have hwgen : (D ^ k) w = 0 := by
      simpa only [D, w, pow_succ, Module.End.mul_apply] using hgen
    have hwf : (F ^ (n + 1)) w = 0 := by
      have hh := lie_h_pow_f (K := K) t v (n + 1)
      rw [hfv, lie_zero, smul_zero, sub_zero] at hh
      rw [hwdef, map_sub, map_smul, ← hh, hfv, smul_zero, sub_zero]
    have hwh := ih w hw hwgen hwf
    exact highest_lift_has_weight t n v w hv hw (by rw [hwdef]; module) hwh hfv

lemma casimir_commute_of_mem {x : L} (hx : x ∈ t.toLieSubalgebra K) :
    Commute (casimir (K := K) (M := M) (h := h) (e := e) (f := f))
      (toEnd K L M x) := by
  obtain ⟨a,b,c,rfl⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hx
  rw [t.lie_e_f, map_add, map_add, map_smul, map_smul, map_smul]
  exact ((casimir_commute_e t).smul_right a).add_right
    ((casimir_commute_f t).smul_right b) |>.add_right ((casimir_commute_h t).smul_right c)

/-- The Casimir eigenspace is a subrepresentation when the triple spans the acting algebra. -/
def casimirEigenspace (ht : t.toLieSubalgebra K = ⊤) (c : K) : LieSubmodule K L M where
  __ := (casimir (K := K) (M := M) (h := h) (e := e) (f := f)).eigenspace c
  lie_mem {x v} hv := by
    change v ∈ (casimir (K := K) (h := h) (e := e) (f := f)).eigenspace c at hv
    change ⁅x, v⁆ ∈ (casimir (K := K) (h := h) (e := e) (f := f)).eigenspace c
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have hx : x ∈ t.toLieSubalgebra K := by rw [ht]; trivial
    have hc := casimir_commute_of_mem (M := M) t hx
    have he := LinearMap.congr_fun hc.eq v
    change casimir ⁅x, v⁆ = ⁅x, casimir v⁆ at he
    rw [he, hv, lie_smul]

lemma casimir_eigenvalue_nat [Module.Finite K M] [IsAlgClosed K]
    (ht : t.toLieSubalgebra K = ⊤) {c : K}
    (hc : (casimir (K := K) (M := M) (h := h) (e := e) (f := f)).HasEigenvalue c) :
    ∃ n : ℕ, c = (n : K) * ((n : K) + 2) := by
  let S := casimirEigenspace (M := M) t ht c
  let : Nontrivial S := (LieSubmodule.nontrivial_iff_ne_bot K L M).mpr
    (fun hb => hc (congrArg LieSubmodule.toSubmodule hb))
  obtain ⟨μ, v, hv, P⟩ := IsSl2Triple.exists_hasPrimitiveVectorWith (R := K) (M := S) t
  obtain ⟨n, hn⟩ := P.exists_nat
  have hnv : (v : M) ≠ 0 := fun he => hv (Subtype.ext he)
  have PM : t.HasPrimitiveVectorWith (v : M) μ :=
    ⟨hnv, congrArg Subtype.val P.lie_h, congrArg Subtype.val P.lie_e⟩
  have he := casimir_primitive t PM
  have hvC : casimir (K := K) (h := h) (e := e) (f := f) (v : M) = c • (v : M) :=
    Module.End.mem_eigenspace_iff.mp v.property
  rw [hvC, hn] at he
  exact ⟨n, (smul_left_injective K hnv) he⟩

lemma casimir_symm :
    casimir (K := K) (M := M) (h := -h) (e := f) (f := e) =
      casimir (K := K) (M := M) (h := h) (e := e) (f := f) := by
  simp only [casimir, map_neg]
  linear_combination (norm := noncomm_ring) 4 * relEF (K := K) (M := M) t

omit t in
lemma nat_casimir_injective : Function.Injective (fun n : ℕ => (n : K) * ((n : K) + 2)) := by
  intro n m he
  have hp : ((n : K) - m) * ((n : K) + m + 2) = 0 := by
    linear_combination he
  have hnz : (n : K) + m + 2 ≠ 0 := by
    exact_mod_cast (show n + m + 2 ≠ 0 by omega)
  exact Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hnz))

/-- Starting from a specified h eigenvector, raising reaches a primitive vector and
retains its precise weight displacement. -/
lemma exists_primitive_above [Module.Finite K M] {μ : K} {v : M}
    (hv : v ≠ 0) (hhv : ⁅h, v⁆ = μ • v) :
    ∃ j : ℕ, t.HasPrimitiveVectorWith ((E ^ j) v) (μ + 2 * (j : K)) := by
  classical
  let evals (j : ℕ) : K := μ + 2 * j
  let vecs (j : ℕ) : M := (E ^ j) v
  have hz : ∃ k, vecs k = 0 := by
    by_contra! contra
    have hi : Function.Injective evals := fun a b hab => by
      simpa [evals, add_right_inj, mul_eq_mul_left_iff, Nat.cast_inj] using hab
    have he (lam : Set.range evals) : (H).HasEigenvector lam (vecs lam.property.choose) := by
      refine ⟨?_, contra _⟩
      rw [Module.End.mem_eigenspace_iff, toEnd_apply_apply]
      exact (t.lie_h_pow_toEnd_e hhv _).trans
        (congrArg (fun z : K => z • vecs lam.property.choose) lam.property.choose_spec)
    have := ((H).eigenvectors_linearIndependent (Set.range evals) _ he).finite
    exact (Set.infinite_range_of_injective hi) (Set.toFinite _)
  obtain ⟨j, hj, hjz⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv hz
  refine ⟨j, ⟨hj, t.lie_h_pow_toEnd_e hhv j, ?_⟩⟩
  simpa only [vecs, pow_succ', Module.End.mul_apply, toEnd_apply_apply] using hjz

lemma eigenvalue_below_highest [Module.Finite K M] (n : ℕ)
    (hc : ∀ c : K,
      (casimir (K := K) (M := M) (h := h) (e := e) (f := f)).HasEigenvalue c →
        c = (n : K) * ((n : K) + 2))
    {μ : K} (hμ : (H).HasEigenvalue μ) : ∃ j : ℕ, μ = (n : K) - 2 * j := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  obtain ⟨j, P⟩ := exists_primitive_above t hv.2 hv.apply_eq_smul
  obtain ⟨m, hm⟩ := P.exists_nat
  have hC : (casimir (K := K) (M := M) (h := h) (e := e) (f := f)).HasEigenvalue
      ((m : K) * ((m : K) + 2)) := by
    intro hz
    have hvC : (E ^ j) v ∈ (casimir (K := K) (h := h) (e := e) (f := f)).eigenspace
        ((m : K) * ((m : K) + 2)) := by
      rw [Module.End.mem_eigenspace_iff]
      simpa only [hm] using casimir_primitive t P
    change (casimir (K := K) (h := h) (e := e) (f := f)).eigenspace
      ((m : K) * ((m : K) + 2)) = ⊥ at hz
    rw [hz] at hvC
    exact P.ne_zero hvC
  have hmn : m = n := nat_casimir_injective (K := K) (hc _ hC)
  refine ⟨j, ?_⟩
  rw [hmn] at hm
  exact eq_sub_iff_add_eq.mpr hm

lemma eigenvalue_in_string [Module.Finite K M] (n : ℕ)
    (hc : ∀ c : K,
      (casimir (K := K) (M := M) (h := h) (e := e) (f := f)).HasEigenvalue c →
        c = (n : K) * ((n : K) + 2))
    {μ : K} (hμ : (H).HasEigenvalue μ) :
    ∃ j : ℕ, j ≤ n ∧ μ = (n : K) - 2 * j := by
  obtain ⟨j, hj⟩ := eigenvalue_below_highest t n hc hμ
  have hneg : (toEnd K L M (-h)).HasEigenvalue (-μ) := by
    obtain ⟨v,hv⟩ := hμ.exists_hasEigenvector
    intro hz
    have hvn : v ∈ (toEnd K L M (-h)).eigenspace (-μ) := by
      rw [Module.End.mem_eigenspace_iff]
      simpa only [map_neg, LinearMap.neg_apply, neg_smul] using congrArg Neg.neg hv.apply_eq_smul
    change (toEnd K L M (-h)).eigenspace (-μ) = ⊥ at hz
    rw [hz] at hvn
    exact hv.2 hvn
  have hcs : ∀ c : K,
      (casimir (K := K) (M := M) (h := -h) (e := f) (f := e)).HasEigenvalue c →
        c = (n : K) * ((n : K) + 2) := by
    rw [casimir_symm t]
    exact hc
  obtain ⟨k,hk⟩ := eigenvalue_below_highest t.symm n hcs hneg
  have he : (2 : K) * ((n : K) - j - k) = 0 := by linear_combination -hj -hk
  have hz : (n : K) - j - k = 0 := (mul_eq_zero.mp he).resolve_left (by norm_num)
  have hcast : ((j + k : ℕ) : K) = n := by
    push_cast
    linear_combination -hz
  have hjk : j + k = n := Nat.cast_injective hcast
  exact ⟨j, by omega, hj⟩

omit [CharZero K] in
lemma gen_shift_e (μ : K) (k : ℕ) {v : M}
    (hv : ((H - μ • (1 : Module.End K M)) ^ k) v = 0) :
    ((H - (μ + 2) • (1 : Module.End K M)) ^ k) (E v) = 0 := by
  have hs : SemiconjBy E (H - μ • (1 : Module.End K M))
      (H - (μ + 2) • (1 : Module.End K M)) := by
    ext v
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, toEnd_apply_apply, lie_sub, lie_smul]
    rw [leibniz_lie, ← lie_skew e h, t.lie_h_e_smul K, neg_lie, smul_lie]
    module
  have he := LinearMap.congr_fun (hs.pow_right k) v
  simpa only [Module.End.mul_apply, hv, map_zero] using he.symm

omit [CharZero K] in
lemma gen_shift_f (μ : K) (k : ℕ) {v : M}
    (hv : ((H - μ • (1 : Module.End K M)) ^ k) v = 0) :
    ((H - (μ - 2) • (1 : Module.End K M)) ^ k) (F v) = 0 := by
  have hs : SemiconjBy F (H - μ • (1 : Module.End K M))
      (H - (μ - 2) • (1 : Module.End K M)) := by
    ext v
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, toEnd_apply_apply, lie_sub, lie_smul]
    rw [leibniz_lie, ← lie_skew f h, t.lie_lie_smul_f K, neg_neg, smul_lie]
    module
  have he := LinearMap.congr_fun (hs.pow_right k) v
  simpa only [Module.End.mul_apply, hv, map_zero] using he.symm

lemma primitive_weight_eq [Module.Finite K M] (n : ℕ)
    (hc : ∀ c : K,
      (casimir (K := K) (M := M) (h := h) (e := e) (f := f)).HasEigenvalue c →
        c = (n : K) * ((n : K) + 2))
    {μ : K} {v : M} (P : t.HasPrimitiveVectorWith v μ) : μ = (n : K) := by
  obtain ⟨m, hm⟩ := P.exists_nat
  have hC : (casimir (K := K) (M := M) (h := h) (e := e) (f := f)).HasEigenvalue
      ((m : K) * ((m : K) + 2)) := by
    intro hz
    have hvC : v ∈ (casimir (K := K) (h := h) (e := e) (f := f)).genEigenspace
        ((m : K) * ((m : K) + 2)) 1 := by
      change v ∈ (casimir (K := K) (h := h) (e := e) (f := f)).eigenspace _
      rw [Module.End.mem_eigenspace_iff]
      simpa only [hm] using casimir_primitive t P
    rw [hz] at hvC
    exact P.ne_zero hvC
  exact hm.trans (congrArg (fun z : ℕ => (z : K)) (nat_casimir_injective (K := K) (hc _ hC)))

lemma killed_e_gen_eq_zero [Module.Finite K M] (n : ℕ)
    (hc : ∀ c : K,
      (casimir (K := K) (M := M) (h := h) (e := e) (f := f)).HasEigenvalue c →
        c = (n : K) * ((n : K) + 2))
    {μ : K} (hμ : μ ≠ (n : K)) (k : ℕ) (v : M)
    (hv : ⁅e, v⁆ = 0) (hgen : ((H - μ • (1 : Module.End K M)) ^ k) v = 0) : v = 0 := by
  induction k generalizing v with
  | zero => simpa using hgen
  | succ k ih =>
    let D : Module.End K M := H - μ • (1 : Module.End K M)
    have heD : ⁅e, D v⁆ = 0 := by
      change ⁅e, ⁅h, v⁆ - μ • v⁆ = 0
      rw [lie_sub, lie_smul, leibniz_lie, ← lie_skew e h,
        t.lie_h_e_smul K, neg_lie, smul_lie, hv, lie_zero]
      simp
    have hD : D v = 0 := ih (D v) heD (by
      simpa only [D, pow_succ, Module.End.mul_apply] using hgen)
    by_contra hvn
    have P : t.HasPrimitiveVectorWith v μ :=
      ⟨hvn, sub_eq_zero.mp hD, hv⟩
    exact hμ (primitive_weight_eq t n hc P)

omit t [CharZero K] in
lemma eigenvalue_of_gen_ne_zero {A : Module.End K M} {μ : K} {k : ℕ} {v : M}
    (hv : v ≠ 0) (hgen : ((A - μ • (1 : Module.End K M)) ^ k) v = 0) :
    A.HasEigenvalue μ := by
  apply Module.End.hasEigenvalue_of_hasGenEigenvalue (k := k)
  intro hz
  have hm : v ∈ A.genEigenspace μ k := Module.End.mem_genEigenspace_nat.mpr hgen
  rw [hz] at hm
  exact hv hm

lemma gen_shift_pow_f (μ : K) (k i : ℕ) {v : M}
    (hv : ((H - μ • (1 : Module.End K M)) ^ k) v = 0) :
    ((H - (μ - 2 * (i : K)) • (1 : Module.End K M)) ^ k) ((F ^ i) v) = 0 := by
  induction i with
  | zero => simpa using hv
  | succ i ih =>
    have hs := gen_shift_f t (μ - 2 * (i : K)) k ih
    have he : μ - 2 * ((i + 1 : ℕ) : K) = μ - 2 * (i : K) - 2 := by
      push_cast
      ring
    simpa only [he, pow_succ', Module.End.mul_apply] using hs

lemma top_gen_has_weight [Module.Finite K M] (n : ℕ)
    (hc : ∀ c : K,
      (casimir (K := K) (M := M) (h := h) (e := e) (f := f)).HasEigenvalue c →
        c = (n : K) * ((n : K) + 2))
    (k : ℕ) (v : M) (hgen : ((H - (n : K) • (1 : Module.End K M)) ^ k) v = 0) :
    ⁅h, v⁆ = (n : K) • v := by
  have hev : ⁅e, v⁆ = 0 := by
    by_contra hvn
    have hne := eigenvalue_of_gen_ne_zero hvn (gen_shift_e t (n : K) k hgen)
    obtain ⟨j, _, hj⟩ := eigenvalue_in_string t n hc hne
    have hcast : ((j + 1 : ℕ) : K) = 0 := by
      push_cast
      linear_combination (1 / 2 : K) * hj
    exact Nat.succ_ne_zero j (Nat.cast_eq_zero.mp hcast)
  have hfv : (F ^ (n + 1)) v = 0 := by
    by_contra hvn
    have hne := eigenvalue_of_gen_ne_zero hvn (gen_shift_pow_f t (n : K) k (n + 1) hgen)
    obtain ⟨j, hjn, hj⟩ := eigenvalue_in_string t n hc hne
    have hcast : (j : K) = ((n + 1 : ℕ) : K) := by
      push_cast at hj ⊢
      linear_combination (1 / 2 : K) * hj
    have : j = n + 1 := Nat.cast_injective hcast
    omega
  exact highest_generalized_has_weight t n k v hev hgen hfv

lemma string_gen_has_weight [Module.Finite K M] (n : ℕ)
    (hc : ∀ c : K,
      (casimir (K := K) (M := M) (h := h) (e := e) (f := f)).HasEigenvalue c →
        c = (n : K) * ((n : K) + 2))
    (j k : ℕ) (v : M)
    (hgen : ((H - ((n : K) - 2 * (j : K)) • (1 : Module.End K M)) ^ k) v = 0) :
    ⁅h, v⁆ = ((n : K) - 2 * (j : K)) • v := by
  induction j generalizing v with
  | zero => simpa using top_gen_has_weight t n hc k v (by simpa using hgen)
  | succ j ih =>
    let μ : K := (n : K) - 2 * ((j + 1 : ℕ) : K)
    have hshift : μ + 2 = (n : K) - 2 * (j : K) := by dsimp [μ]; push_cast; ring
    have hEv := gen_shift_e t μ k hgen
    rw [hshift] at hEv
    have hhEv : ⁅h, ⁅e, v⁆⁆ = (μ + 2) • ⁅e, v⁆ := by
      rw [hshift]
      exact ih (E v) hEv
    let D : Module.End K M := H - μ • (1 : Module.End K M)
    have heD : ⁅e, D v⁆ = 0 := by
      change ⁅e, ⁅h, v⁆ - μ • v⁆ = 0
      rw [lie_sub, lie_smul, leibniz_lie, ← lie_skew e h,
        t.lie_h_e_smul K, neg_lie, smul_lie, hhEv]
      module
    have hDgen : (D ^ k) (D v) = 0 := by
      rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]
      change D (((H - μ • (1 : Module.End K M)) ^ k) v) = 0
      rw [hgen, map_zero]
    have hμ : μ ≠ (n : K) := by
      intro he
      have hz : ((j + 1 : ℕ) : K) = 0 := by
        dsimp [μ] at he
        linear_combination -(1 / 2 : K) * he
      exact Nat.succ_ne_zero j (Nat.cast_eq_zero.mp hz)
    exact sub_eq_zero.mp (killed_e_gen_eq_zero t n hc hμ k (D v) heD hDgen)

lemma gen_has_weight_of_casimir_spectrum [Module.Finite K M] (n : ℕ)
    (hc : ∀ c : K,
      (casimir (K := K) (M := M) (h := h) (e := e) (f := f)).HasEigenvalue c →
        c = (n : K) * ((n : K) + 2))
    (μ : K) (k : ℕ) (v : M)
    (hgen : ((H - μ • (1 : Module.End K M)) ^ k) v = 0) : ⁅h, v⁆ = μ • v := by
  by_cases hv : v = 0
  · simp [hv]
  have he := eigenvalue_of_gen_ne_zero hv hgen
  obtain ⟨j, _, rfl⟩ := eigenvalue_in_string t n hc he
  exact string_gen_has_weight t n hc j k v hgen

lemma eigenspaces_span_of_casimir_spectrum [Module.Finite K M] [IsAlgClosed K] (n : ℕ)
    (hc : ∀ c : K,
      (casimir (K := K) (M := M) (h := h) (e := e) (f := f)).HasEigenvalue c →
        c = (n : K) * ((n : K) + 2)) :
    (⨆ μ : K, (H).eigenspace μ) = ⊤ := by
  apply top_unique
  rw [← (H).iSup_maxGenEigenspace_eq_top]
  apply iSup_le
  intro μ
  apply le_iSup_of_le μ
  intro v hv
  obtain ⟨k,hk⟩ := Module.End.mem_genEigenspace_top.mp hv
  rw [Module.End.mem_eigenspace_iff]
  exact gen_has_weight_of_casimir_spectrum t n hc μ k v hk

/-- Casimir primary blocks are subrepresentations. -/
def casimirPrimary (ht : t.toLieSubalgebra K = ⊤) (c : K) : LieSubmodule K L M where
  __ := (casimir (K := K) (M := M) (h := h) (e := e) (f := f)).maxGenEigenspace c
  lie_mem {x v} hv := by
    have hx : x ∈ t.toLieSubalgebra K := by rw [ht]; trivial
    exact Module.End.mapsTo_genEigenspace_of_comm
      (casimir_commute_of_mem (M := M) t hx) c ⊤ hv

omit t [CharZero K] in
lemma eigenvalue_eq_of_gen {A : Module.End K M} {c d : K} {v : M}
    (hv : v ≠ 0) (hc : v ∈ A.maxGenEigenspace c) (hd : A v = d • v) : c = d := by
  by_contra hne
  have hm : v ∈ A.genEigenspace d 1 := Module.End.mem_eigenspace_iff.mpr hd
  have hz := (A.disjoint_genEigenspace hne ⊤ 1).eq_bot
  have hvb : v ∈ (A.maxGenEigenspace c ⊓ A.genEigenspace d 1) := ⟨hc,hm⟩
  rw [hz] at hvb
  exact hv hvb

omit t [CharZero K] in
lemma casimir_apply_coe (S : LieSubmodule K L M) (v : S) :
    ((casimir (K := K) (M := S) (h := h) (e := e) (f := f) v : S) : M) =
      casimir (K := K) (M := M) (h := h) (e := e) (f := f) (v : M) := by
  rfl

lemma primary_casimir_spectrum (ht : t.toLieSubalgebra K = ⊤) (c d : K)
    (hd : (casimir (K := K) (M := casimirPrimary (M := M) t ht c)
      (h := h) (e := e) (f := f)).HasEigenvalue d) : d = c := by
  obtain ⟨v,hv⟩ := hd.exists_hasEigenvector
  have hvn : (v : M) ≠ 0 := fun he => hv.2 (Subtype.ext he)
  have hde : casimir (K := K) (M := M) (h := h) (e := e) (f := f) (v : M) =
      d • (v : M) := by
    exact congrArg Subtype.val hv.apply_eq_smul
  exact (eigenvalue_eq_of_gen hvn v.property hde).symm

lemma primary_eigenspaces_span [Module.Finite K M] [IsAlgClosed K]
    (ht : t.toLieSubalgebra K = ⊤) (c : K) :
    (⨆ μ : K, (toEnd K L (casimirPrimary (M := M) t ht c) h).eigenspace μ) = ⊤ := by
  let S := casimirPrimary (M := M) t ht c
  classical
  by_cases hS : Subsingleton S
  · let := hS
    exact Subsingleton.elim _ _
  let : Nontrivial S := not_subsingleton_iff_nontrivial.mp hS
  obtain ⟨d,hd⟩ := Module.End.exists_eigenvalue
    (casimir (K := K) (M := S) (h := h) (e := e) (f := f))
  obtain ⟨n,hn⟩ := casimir_eigenvalue_nat (M := S) t ht hd
  apply eigenspaces_span_of_casimir_spectrum t n
  intro z hz
  exact (primary_casimir_spectrum t ht c z hz).trans
    ((primary_casimir_spectrum t ht c d hd).symm.trans hn)

/-- The h operator is diagonalizable on every finite representation of a Lie algebra
spanned by the sl2 triple. -/
lemma eigenspaces_span_of_span_eq_top [Module.Finite K M] [IsAlgClosed K]
    (ht : t.toLieSubalgebra K = ⊤) : (⨆ μ : K, (H).eigenspace μ) = ⊤ := by
  apply top_unique
  rw [← (casimir (K := K) (M := M) (h := h) (e := e) (f := f)).iSup_maxGenEigenspace_eq_top]
  apply iSup_le
  intro c
  let S := casimirPrimary (M := M) t ht c
  change S.toSubmodule ≤ _
  have he : S.toSubmodule = (⊤ : Submodule K S).map S.toSubmodule.subtype := by simp
  rw [he, ← primary_eigenspaces_span t ht c, Submodule.map_iSup]
  apply iSup_le
  intro μ
  apply le_iSup_of_le μ
  rintro _ ⟨v,hv,rfl⟩
  have hv1 : v ∈ (toEnd K L S h).eigenspace μ := hv
  rw [Module.End.mem_eigenspace_iff] at hv1 ⊢
  exact congrArg Subtype.val hv1

omit t in
lemma isSemisimple_of_eigenspaces_span [Module.Finite K M] [IsAlgClosed K]
    (A : Module.End K M) (hspan : (⨆ μ : K, A.eigenspace μ) = ⊤) : A.IsSemisimple := by
  obtain ⟨N, _, S, hcomm, hn, hs, he⟩ := A.exists_isNilpotent_isSemisimple
  have hAS : Commute A S := Algebra.commute_of_mem_adjoin_self hcomm
  have hnil : IsNilpotent (A - S) := by simpa [he] using hn
  have hle : (⨆ μ : K, A.eigenspace μ) ≤ LinearMap.ker (A - S) := by
    apply iSup_le
    intro μ v hv
    have hvS := Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil
      hv hAS hs.isFinitelySemisimple hnil
    change A v - S v = 0
    rw [hvS, Module.End.mem_eigenspace_iff.mp hv, sub_self]
  rw [hspan] at hle
  have hzero : A - S = 0 := LinearMap.ker_eq_top.mp (top_unique hle)
  simpa only [sub_eq_zero.mp hzero] using hs

set_option maxHeartbeats 1000000 in
/-- Ordinary h-weight decomposition for every finite representation of an ambient
Lie algebra containing an sl2 triple. -/
lemma eigenspaces_span [Module.Finite K M] [IsAlgClosed K] :
    (⨆ μ : K, (H).eigenspace μ) = ⊤ := by
  let S := t.toLieSubalgebra K
  have hhm : h ∈ S := IsSl2Triple.mem_toLieSubalgebra_iff.mpr
    ⟨0,0,1,by simp [t.lie_e_f]⟩
  have hem : e ∈ S := IsSl2Triple.mem_toLieSubalgebra_iff.mpr
    ⟨1,0,0,by simp⟩
  have hfm : f ∈ S := IsSl2Triple.mem_toLieSubalgebra_iff.mpr
    ⟨0,1,0,by simp⟩
  let hh : S := ⟨h,hhm⟩
  let ee : S := ⟨e,hem⟩
  let ff : S := ⟨f,hfm⟩
  have tt : IsSl2Triple hh ee ff :=
    { h_ne_zero := fun he => t.h_ne_zero (congrArg Subtype.val he)
      lie_e_f := Subtype.ext t.lie_e_f
      lie_h_e_nsmul := Subtype.ext t.lie_h_e_nsmul
      lie_h_f_nsmul := Subtype.ext t.lie_h_f_nsmul }
  have htt : tt.toLieSubalgebra K = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a,b,c,hx⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp x.property
    apply IsSl2Triple.mem_toLieSubalgebra_iff.mpr
    exact ⟨a,b,c,Subtype.ext hx⟩
  have hspan := eigenspaces_span_of_span_eq_top (K := K) (L := S) (M := M) (h := hh) (e := ee) (f := ff) tt htt
  have heq : toEnd K S M hh = toEnd K L M h := rfl
  rw [heq] at hspan
  exact hspan

/-- The h operator is semisimple in every finite-dimensional representation. -/
lemma isSemisimple_h [Module.Finite K M] [IsAlgClosed K] : (H).IsSemisimple :=
  isSemisimple_of_eigenspaces_span H (eigenspaces_span t)

end BGG.FiniteRepresentationSl2

