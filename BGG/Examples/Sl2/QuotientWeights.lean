import BGG.Examples.Sl2.Quotient
import BGG.Examples.Sl2.Weights
import BGG.Examples.Sl2.LocalNilpotence

noncomputable section
namespace BGG.Sl2.Verma

/-- The PBW-shaped monomials form a basis of the actual relation quotient in rank one. -/
def quotientBasis (μ : ℂ) : Module.Basis ℕ ℂ (Delta μ) :=
  Finsupp.basisSingleOne.map (quotientEquiv μ).symm

@[simp] theorem quotientBasis_apply (μ : ℂ) (n : ℕ) :
    quotientBasis μ n = monomial μ n := by
  apply (quotientEquiv μ).injective
  simp [quotientBasis, v]

/-- A vector in the relation quotient has weight μ-2n exactly when it is a scalar
multiple of the nth monomial. This is an ordinary eigenspace statement. -/
theorem quotient_weight_iff (μ : ℂ) (n : ℕ) (q : Delta μ) :
    ι h • q = (μ - 2 * (n : ℂ)) • q ↔ ∃ c : ℂ, q = c • monomial μ n := by
  constructor
  · intro hw
    have he : quotientEquiv μ q ∈ (cartan μ).eigenspace (μ - 2 * (n : ℂ)) := by
      apply Module.End.mem_eigenspace_iff.mpr
      have hh := congrArg (quotientEquiv μ) hw
      simpa only [quotientEquiv_ι_smul, representation_h, map_smul] using hh
    rw [eigenspace_eq_span] at he
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he
    refine ⟨c, (quotientEquiv μ).injective ?_⟩
    simpa only [map_smul, quotientEquiv_monomial] using hc.symm
  · rintro ⟨c, rfl⟩
    rw [smul_comm, h_monomial, smul_comm c]

theorem quotient_no_other_weights (μ a : ℂ) (ha : ∀ n : ℕ, a ≠ μ - 2 * (n : ℂ))
    (q : Delta μ) (hq : ι h • q = a • q) : q = 0 := by
  apply (quotientEquiv μ).injective
  rw [map_zero]
  have he : quotientEquiv μ q ∈ (cartan μ).eigenspace a := by
    apply Module.End.mem_eigenspace_iff.mpr
    have hh := congrArg (quotientEquiv μ) hq
    simpa only [quotientEquiv_ι_smul, representation_h, map_smul] using hh
  rw [eigenspace_eq_bot μ a ha] at he
  exact he

lemma quotientEquiv_e_pow (μ : ℂ) (n : ℕ) (q : Delta μ) :
    quotientEquiv μ ((ι e)^n • q) = (raise μ ^ n) (quotientEquiv μ q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, quotientEquiv_ι_smul, representation_e, ih,
      pow_succ', Module.End.mul_apply]

theorem quotient_raise_locally_nilpotent (μ : ℂ) (q : Delta μ) :
    ∃ n : ℕ, (ι e)^n • q = 0 := by
  obtain ⟨n, hn⟩ := raise_locally_nilpotent μ (quotientEquiv μ q)
  refine ⟨n, (quotientEquiv μ).injective ?_⟩
  rw [quotientEquiv_e_pow, hn, map_zero]

end BGG.Sl2.Verma
