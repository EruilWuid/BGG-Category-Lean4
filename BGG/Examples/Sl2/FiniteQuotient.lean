import BGG.Examples.Sl2.Embedding
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace BGG.Sl2.Verma

abbrev FiniteSpace (m : ℕ) := Fin (m + 1) → ℂ

def truncate (m : ℕ) : Space →ₗ[ℂ] FiniteSpace m where
  toFun w i := w i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem truncate_apply (m : ℕ) (w : Space) (i : Fin (m + 1)) :
    truncate m w i = w i := rfl

theorem truncate_surjective (m : ℕ) : Function.Surjective (truncate m) := by
  intro w
  refine ⟨Finsupp.embDomain ⟨Fin.val, Fin.val_injective⟩ (Finsupp.equivFunOnFinite.symm w), ?_⟩
  ext i
  exact Finsupp.embDomain_apply_self _ _ i

theorem ker_truncate (m : ℕ) : LinearMap.ker (truncate m) = LinearMap.range (shift m) := by
  ext w
  constructor
  · intro hw
    let t := Finsupp.comapDomain (fun n : ℕ => n + (m + 1)) w
      (fun a _ b _ h => Nat.add_right_cancel h)
    refine ⟨t, ?_⟩
    ext n
    by_cases hn : n ≤ m
    · rw [shift_coeff_low m t n hn]
      exact (congrFun hw ⟨n, by omega⟩).symm
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + (m + 1) := ⟨n - (m + 1), by omega⟩
      rw [shift_coeff]
      rfl
  · rintro ⟨t, rfl⟩
    ext i
    exact shift_coeff_low m t i (by omega)

abbrev FiniteQuotient (m : ℕ) := Space ⧸ LinearMap.range (shift m)

def finiteQuotientEquiv (m : ℕ) : FiniteQuotient m ≃ₗ[ℂ] FiniteSpace m :=
  (Submodule.quotEquivOfEq _ _ (ker_truncate m).symm).trans
    ((truncate m).quotKerEquivOfSurjective (truncate_surjective m))

theorem finiteQuotient_finrank (m : ℕ) : Module.finrank ℂ (FiniteQuotient m) = m + 1 := by
  rw [(finiteQuotientEquiv m).finrank_eq]
  simp [FiniteSpace]

/-- Lowering and raising on the finite coefficient model. -/
def finiteLower (m : ℕ) : Module.End ℂ (FiniteSpace m) where
  toFun w i := if h : i.val = 0 then 0 else w ⟨i.val - 1, by omega⟩
  map_add' a b := by ext i; dsimp; split <;> simp
  map_smul' c w := by ext i; dsimp; split <;> simp

def finiteRaise (m : ℕ) : Module.End ℂ (FiniteSpace m) where
  toFun w i := if h : i.val + 1 < m + 1 then
    ((i.val + 1 : ℂ) * (m - i.val)) * w ⟨i.val + 1, h⟩ else 0
  map_add' a b := by ext i; dsimp; split <;> simp [mul_add]
  map_smul' c w := by ext i; dsimp; split <;> simp [mul_left_comm]

def finiteCartan (m : ℕ) : Module.End ℂ (FiniteSpace m) where
  toFun w i := ((m : ℂ) - 2 * i.val) * w i
  map_add' a b := by ext i; simp [mul_add]
  map_smul' c w := by ext i; simp [mul_left_comm]

def fv (m : ℕ) (i : Fin (m + 1)) : FiniteSpace m := Pi.single i 1

lemma finiteRaise_pow_coeff_zero (m r : ℕ) (w : FiniteSpace m) (i : Fin (m + 1))
    (h : m < i.val + r) : ((finiteRaise m ^ r) w) i = 0 := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (if hi : i.val + 1 < m + 1 then _ else 0) = 0
    split
    · rename_i hi
      rw [ih ⟨i.val + 1, hi⟩ (by simp only; omega), mul_zero]
    · rfl

lemma finiteRaise_nilpotent (m : ℕ) : (finiteRaise m) ^ (m + 1) = 0 := by
  apply LinearMap.ext
  intro w
  ext i
  exact finiteRaise_pow_coeff_zero m (m + 1) w i (by omega)

lemma finiteRaise_ker (m : ℕ) {w : FiniteSpace m} (hw : finiteRaise m w = 0) :
    w = w ⟨0, by omega⟩ • fv m ⟨0, by omega⟩ := by
  have hz (j : Fin (m + 1)) (hj : j.val ≠ 0) : w j = 0 := by
    let i : Fin (m + 1) := ⟨j.val - 1, by omega⟩
    have hi : i.val + 1 = j.val := by dsimp [i]; omega
    have hc := congrFun hw i
    change (if h : i.val + 1 < m + 1 then
      ((i.val + 1 : ℂ) * (m - i.val)) * w ⟨i.val + 1, h⟩ else 0) = 0 at hc
    rw [dite_eq_left (by omega)] at hc
    have he : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = j := Fin.ext hi
    rw [he] at hc
    have h1 : (i.val + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : i.val + 1 ≠ 0)
    have h2 : (m : ℂ) - i.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ i.val))
    exact (mul_eq_zero.mp hc).resolve_left (mul_ne_zero h1 h2)
  ext j
  by_cases hj : j.val = 0
  · have he : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [he]
    simp [fv]
  · have he : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h)
    change j ≠ 0 at he
    simp [fv, hz j hj, he]

lemma finiteLower_fv_succ (m : ℕ) (n : ℕ) (hn : n + 1 < m + 1) :
    finiteLower m (fv m ⟨n, by omega⟩) = fv m ⟨n + 1, hn⟩ := by
  ext i
  change (if h : i.val = 0 then 0 else (fv m ⟨n, by omega⟩) ⟨i.val - 1, by omega⟩) = _
  by_cases hi : i.val = 0
  · rw [dite_eq_left hi]
    have he : i ≠ ⟨n + 1, hn⟩ := by intro h; have := congrArg Fin.val h; simp only at this; omega
    simp [fv, he]
  · rw [dite_eq_right hi]
    simp only [fv, Pi.single_apply]
    have he : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) = ⟨n, by omega⟩ ↔ i = ⟨n + 1, hn⟩ := by
      simp only [Fin.ext_iff]
      omega
    simp only [he]

lemma finiteLower_pow_zero (m n : ℕ) (hn : n < m + 1) :
    (finiteLower m ^ n) (fv m 0) = fv m ⟨n, hn⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih (by omega)]
    exact finiteLower_fv_succ m n hn

lemma finite_basis_span (m : ℕ) : Submodule.span ℂ (Set.range (fv m)) = ⊤ := by
  have h : fv m = fun i => (Pi.basisFun ℂ (Fin (m + 1))) i := by
    funext i
    simp [fv, Pi.basisFun_apply]
  rw [h]
  exact (Pi.basisFun ℂ (Fin (m + 1))).span_eq

/-- A nonzero invariant subspace contains the highest-weight vector. -/
lemma finite_highest_mem (m : ℕ) (N : Submodule ℂ (FiniteSpace m))
    (hE : ∀ w ∈ N, finiteRaise m w ∈ N) (hN : N ≠ ⊥) : fv m 0 ∈ N := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  have hex : ∃ n, (finiteRaise m ^ n) w = 0 := ⟨m + 1, by rw [finiteRaise_nilpotent]; rfl⟩
  let n := Nat.find hex
  have hn : (finiteRaise m ^ n) w = 0 := Nat.find_spec hex
  have hn0 : n ≠ 0 := by intro h; apply hw0; simpa [h] using hn
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hr0 : (finiteRaise m ^ r) w ≠ 0 := by
    apply Nat.find_min hex
    omega
  have hpow (s : ℕ) : (finiteRaise m ^ s) w ∈ N := by
    induction s with
    | zero => simpa using hw
    | succ s hs => simpa only [pow_succ', Module.End.mul_apply] using hE _ hs
  have hker : finiteRaise m ((finiteRaise m ^ r) w) = 0 := by
    simpa only [hr, pow_succ', Module.End.mul_apply] using hn
  have heq := finiteRaise_ker m hker
  have hc : ((finiteRaise m ^ r) w) 0 ≠ 0 := by
    intro hc
    apply hr0
    simpa [hc] using heq
  have hmem := hpow r
  rw [heq] at hmem
  exact (N.smul_mem_iff hc).mp hmem

/-- The finite model has no proper nonzero subspace invariant under raising and lowering. -/
theorem finite_simple (m : ℕ) (N : Submodule ℂ (FiniteSpace m))
    (hE : ∀ w ∈ N, finiteRaise m w ∈ N)
    (hF : ∀ w ∈ N, finiteLower m w ∈ N) : N = ⊥ ∨ N = ⊤ := by
  by_cases hN : N = ⊥
  · exact Or.inl hN
  right
  have hv := finite_highest_mem m N hE hN
  have hpow (n : ℕ) : (finiteLower m ^ n) (fv m 0) ∈ N := by
    induction n with
    | zero => simpa using hv
    | succ n hn => simpa only [pow_succ', Module.End.mul_apply] using hF _ hn
  apply top_unique
  rw [← finite_basis_span m, Submodule.span_le]
  rintro w ⟨i, rfl⟩
  have h := hpow i.val
  rw [finiteLower_pow_zero m i.val i.isLt] at h
  exact h

lemma truncate_lower (m : ℕ) (w : Space) :
    truncate m (lower w) = finiteLower m (truncate m w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single n c =>
    rw [← Finsupp.smul_single_one n c]
    change truncate m (lower (c • v n)) = finiteLower m (truncate m (c • v n))
    simp only [map_smul, lower_v]
    congr 1
    ext i
    change (v (n + 1)) i = if h : i.val = 0 then 0 else (v n) (i.val - 1)
    split
    · rename_i hi
      simp [v, hi]
    · rename_i hi
      have hiff : n + 1 = i.val ↔ n = i.val - 1 := by omega
      simp only [v, Finsupp.single_apply, hiff]

lemma truncate_raise (m : ℕ) (w : Space) :
    truncate m (raise (m : ℂ) w) = finiteRaise m (truncate m w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single n c =>
    rw [← Finsupp.smul_single_one n c]
    change truncate m (raise (m : ℂ) (c • v n)) = finiteRaise m (truncate m (c • v n))
    simp only [map_smul]
    congr 1
    cases n with
    | zero =>
      rw [raise_v_zero, map_zero]
      ext i
      change 0 = if h : i.val + 1 < m + 1 then
        ((i.val + 1 : ℂ) * (m - i.val)) * (v 0) (i.val + 1) else 0
      split <;> simp [v]
    | succ n =>
      rw [raise_v_succ]
      ext i
      change (((n + 1 : ℂ) * (m - n)) • v n) i =
        if h : i.val + 1 < m + 1 then
          ((i.val + 1 : ℂ) * (m - i.val)) * (v (n + 1)) (i.val + 1) else 0
      split
      · simp only [v, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, Nat.add_right_cancel_iff]
        split_ifs with h
        · subst n; rfl
        · simp
      · rename_i hi
        have him : i.val = m := by omega
        by_cases hn : n = i.val
        · subst n
          simp [v, him]
        · simp [v, hn]

lemma truncate_cartan (m : ℕ) (w : Space) :
    truncate m (cartan (m : ℂ) w) = finiteCartan m (truncate m w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single n c =>
    rw [← Finsupp.smul_single_one n c]
    change truncate m (cartan (m : ℂ) (c • v n)) = finiteCartan m (truncate m (c • v n))
    simp only [map_smul, cartan_v]
    congr 1
    ext i
    change (((m : ℂ) - 2 * n) • v n) i = ((m : ℂ) - 2 * i.val) * (v n) i
    simp only [v, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    split_ifs with h
    · subst n; rfl
    · simp

end BGG.Sl2.Verma






