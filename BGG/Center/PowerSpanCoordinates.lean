import BGG.Center.PowerSpan
import BGG.Center.SymmetricRestriction

noncomputable section
namespace BGG.Center
open Module MvPolynomial
open scoped Classical
variable {K σ V : Type*} [Field K] [CharZero K] [Fintype σ]
  [AddCommGroup V] [Module K V]

/-- Change polynomial coordinates between two genuine bases of a vector space. -/
def polynomialBasisChange (b c : Basis σ K V) : MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K :=
  (SymmetricAlgebra.equivMvPolynomial c).symm.trans (SymmetricAlgebra.equivMvPolynomial b)

theorem symmetricPolynomial_iota (b : Basis σ K V) (v : V) :
    SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι K V v) = b.constr K (X : σ → MvPolynomial σ K) v :=
  SymmetricAlgebra.lift_ι_apply _ _

@[simp] theorem polynomialBasisChange_X (b c : Basis σ K V) (i : σ) :
    polynomialBasisChange b c (X i) = b.constr K (X : σ → MvPolynomial σ K) (c i) := by
  simp only [polynomialBasisChange, AlgEquiv.trans_apply,
    SymmetricAlgebra.equivMvPolynomial_symm_X, symmetricPolynomial_iota]

theorem basisLinearPolynomial_homogeneous (b : Basis σ K V) (v : V) :
    (b.constr K (X : σ → MvPolynomial σ K) v).IsHomogeneous 1 := by
  classical
  rw [← b.sum_repr v, map_sum]
  apply (homogeneousSubmodule σ K 1).sum_mem
  intro i hi
  rw [map_smul, Basis.constr_basis]
  exact (homogeneousSubmodule σ K 1).smul_mem _ (isHomogeneous_X K i)

/-- A linear substitution preserves homogeneous degree. -/
theorem algHom_preserves_homogeneous (e : MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
    (he : ∀ i, (e (X i)).IsHomogeneous 1) {p : MvPolynomial σ K} {d : ℕ}
    (hp : p.IsHomogeneous d) : (e p).IsHomogeneous d := by
  have hmap : MvPolynomial.aeval (fun i => e (X i)) = e := by ext i; simp
  rw [← hmap]
  simpa only [one_mul, MvPolynomial.aeval_def] using hp.eval₂ (algebraMap K (MvPolynomial σ K))
    (fun i => e (X i)) (fun r => isHomogeneous_C σ r) he

theorem polynomialBasisChange_homogeneous (b c : Basis σ K V)
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    (polynomialBasisChange b c p).IsHomogeneous d :=
  algHom_preserves_homogeneous (polynomialBasisChange b c).toAlgHom (fun i => by
    rw [AlgEquiv.coe_toAlgHom, polynomialBasisChange_X]
    exact basisLinearPolynomial_homogeneous b (c i)) hp

theorem polynomialBasisChange_linearForm (b c : Basis σ K V) (a : σ → K) :
    polynomialBasisChange b c (coordinateLinearForm a) = b.constr K (X : σ → MvPolynomial σ K) (∑ i, a i • c i) := by
  simp only [coordinateLinearForm, map_sum, map_smul, polynomialBasisChange_X]

/-- Any basis lattice, including a Killing-dual weight lattice, gives the same
homogeneous spanning family in the chosen polynomial coordinates. -/
theorem homogeneous_mem_span_basis_nat_powers (b c : Basis σ K V) (d : ℕ)
    {p : MvPolynomial σ K} (hp : p.IsHomogeneous d) :
    p ∈ Submodule.span K (Set.range fun a : σ → ℕ =>
      (b.constr K (X : σ → MvPolynomial σ K) (∑ i, (a i : K) • c i)) ^ d) := by
  let e := polynomialBasisChange b c
  have hs : polynomialBasisChange c b = e.symm := rfl
  have hp' : (e.symm p).IsHomogeneous d := by
    rw [← hs]
    exact polynomialBasisChange_homogeneous c b hp
  have hm := homogeneous_mem_span_nat_powers d hp'
  have he : p ∈ (Submodule.span K (Set.range fun a : σ → ℕ =>
      coordinateLinearForm (fun i => (a i : K)) ^ d)).map e.toLinearMap :=
    ⟨e.symm p, hm, e.apply_symm_apply p⟩
  rw [Submodule.map_span, ← Set.range_comp] at he
  simpa only [Function.comp_def, AlgEquiv.toLinearMap_apply, map_pow,
    polynomialBasisChange_linearForm, e] using he

/-- Finite-group averages of integral lattice powers span homogeneous invariants
in any chosen basis coordinates. -/
theorem invariant_homogeneous_mem_span_average_basis_nat_powers
    {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Module.End K (MvPolynomial σ K)) (b c : Basis σ K V) (d : ℕ)
    {p : MvPolynomial σ K} (hp : p.IsHomogeneous d) (hfix : ∀ g, ρ g p = p) :
    p ∈ Submodule.span K (Set.range fun a : σ → ℕ =>
      finiteGroupAverage ρ ((b.constr K (X : σ → MvPolynomial σ K) (∑ i, (a i : K) • c i)) ^ d)) := by
  have he := invariant_mem_span_averages ρ _ (homogeneous_mem_span_basis_nat_powers b c d hp) hfix
  simpa only [← Set.range_comp, Function.comp_def] using he




/-- The integral grid in a dual basis is sent by any nondegenerate duality
to the integral grid in the transported basis. -/
theorem sum_dual_basis_map (b : Basis σ K V) (sharp : (V →ₗ[K] K) ≃ₗ[K] V)
    (a : σ → K) :
    ∑ i, a i • (b.dualBasis.map sharp) i = sharp (b.constr K a) := by
  have hs := b.dualBasis.sum_repr (b.constr K a)
  simp only [Basis.dualBasis_repr, Basis.constr_basis] at hs
  simp only [Basis.map_apply, ← map_smul, ← map_sum, hs]

/-- Killing-dual versions of dominant integral linear forms are sufficient:
this theorem applies directly with the actual Cartan Killing duality. -/
theorem invariant_homogeneous_mem_span_average_dual_nat_powers
    {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Module.End K (MvPolynomial σ K)) (b : Basis σ K V)
    (sharp : (V →ₗ[K] K) ≃ₗ[K] V) (d : ℕ)
    {p : MvPolynomial σ K} (hp : p.IsHomogeneous d) (hfix : ∀ g, ρ g p = p) :
    p ∈ Submodule.span K (Set.range fun a : σ → ℕ =>
      finiteGroupAverage ρ ((b.constr K (X : σ → MvPolynomial σ K)
        (sharp (b.constr K (fun i => (a i : K))))) ^ d)) := by
  have he := invariant_homogeneous_mem_span_average_basis_nat_powers ρ b
    (b.dualBasis.map sharp) d hp hfix
  simpa only [sum_dual_basis_map] using he

end BGG.Center

