import BGG.Verma.RaisingMatrix
import BGG.Verma.ShapovalovElementPolynomial
import BGG.Enveloping.Associated

/-! Actual negative-weight projections for polynomial Shapovalov families. -/
noncomputable section
open scoped Classical
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
attribute [local instance] lieRingModule lieModule
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "W" => PBW.OrderedWord (finrank K (nNeg H Δ))

/-- The actual homogeneous negative PBW fiber. -/
def negativeWeightFiber (ν : H →ₗ[K] K) : Submodule K UN :=
  Submodule.span K ((orderedMonomialBasis (negativeRootBasis H Δ)) ''
    {w : W | negativeWordWeight H Δ w.val = ν})

/-- Keep precisely the PBW words with prescribed negative root weight. -/
def negativeWeightProjection (ν : H →ₗ[K] K) : UN →ₗ[K] UN := by
  classical
  exact (orderedMonomialBasis (negativeRootBasis H Δ)).constr K (fun w =>
    if negativeWordWeight H Δ w.val = ν then orderedMonomialBasis (negativeRootBasis H Δ) w else 0)

/-- The projection is diagonal in the actual negative PBW basis. -/
theorem negativeWeightProjection_basis (ν : H →ₗ[K] K) (w : W) :
    negativeWeightProjection H Δ ν (orderedMonomialBasis (negativeRootBasis H Δ) w) =
      if negativeWordWeight H Δ w.val = ν then orderedMonomialBasis (negativeRootBasis H Δ) w else 0 := by
  classical
  exact (orderedMonomialBasis (negativeRootBasis H Δ)).constr_basis K _ w

/-- Projection fixes every vector in its target weight fiber. -/
theorem negativeWeightProjection_eq_self (ν : H →ₗ[K] K) {u : UN}
    (hu : u ∈ negativeWeightFiber H Δ ν) : negativeWeightProjection H Δ ν u = u := by
  classical
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w,hw,rfl⟩ := hu
    rw [negativeWeightProjection_basis, ite_eq_left (show negativeWordWeight H Δ w.val = ν from hw)]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | smul r x _ hx => rw [map_smul,hx]

/-- Every projected vector really lies in the target negative-weight fiber. -/
theorem negativeWeightProjection_mem (ν : H →ₗ[K] K) (u : UN) :
    negativeWeightProjection H Δ ν u ∈ negativeWeightFiber H Δ ν := by
  classical
  rw [negativeWeightProjection, Basis.constr_apply]
  apply Submodule.sum_mem
  intro w hw
  apply Submodule.smul_mem
  split_ifs with hwt
  · exact Submodule.subset_span ⟨w,hwt,rfl⟩
  · exact Submodule.zero_mem _

/-- Discarding weight components cannot increase negative PBW word degree. -/
theorem negativeWeightProjection_filtration (ν : H →ₗ[K] K) (d : ℕ) {u : UN}
    (hu : u ∈ wordFiltration (negativeRootBasis H Δ) d) :
    negativeWeightProjection H Δ ν u ∈ wordFiltration (negativeRootBasis H Δ) d := by
  classical
  rw [wordFiltration_eq_ordered_span] at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w,hw,rfl⟩ := hu
    rw [← orderedMonomialBasis_apply, negativeWeightProjection_basis]
    split_ifs
    · simpa only [orderedMonomialBasis_apply] using word_mem_filtration (negativeRootBasis H Δ) w.val hw
    · exact Submodule.zero_mem _
  | zero => simpa only [map_zero] using (wordFiltration (negativeRootBasis H Δ) d).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- Actual Verma weight vectors have their PBW coordinates in the corresponding negative fiber. -/
theorem pbwEquiv_mem_negativeWeightFiber (lam ν : H →ₗ[K] K) {v : Space H Δ lam}
    (hv : v ∈ LieModule.weightSpace (Space H Δ lam) (lam+ν)) :
    pbwEquiv H Δ lam v ∈ negativeWeightFiber H Δ ν := by
  change v ∈ (LieModule.weightSpace (Space H Δ lam) (lam+ν)).toSubmodule at hv
  rw [← raisingWordSpan_eq H Δ lam ν] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w,rfl⟩ := hv
    change pbwEquiv H Δ lam ((pbwEquiv H Δ lam).symm
      (orderedMonomialBasis (negativeRootBasis H Δ) w.val)) ∈ _
    rw [LinearEquiv.apply_symm_apply]
    exact Submodule.subset_span ⟨w.val,w.property,rfl⟩
  | zero => simpa only [map_zero] using (negativeWeightFiber H Δ ν).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- Projecting a polynomial family preserves its specialization whenever that value has the target weight. -/
theorem negativeWeightProjection_family {ι : Type*} (S : Finset ι)
    (u : ι → UN) (c : ι → K) (ν : H →ₗ[K] K)
    (hu : (∑ i ∈ S, c i • u i) ∈ negativeWeightFiber H Δ ν) :
    ∑ i ∈ S, c i • negativeWeightProjection H Δ ν (u i) = ∑ i ∈ S, c i • u i := by
  simpa only [map_sum, map_smul] using negativeWeightProjection_eq_self H Δ ν hu

/-- The projected fixed-division coefficient family remains the exact actual quotient on its weight fiber. -/
theorem quotientFamilyCoefficient_projected {σ ι : Type*} (x : UN) (hx : x ≠ 0)
    (u : ι → UN) (ell : UN →ₗ[K] K) (S : Finset ι)
    (p : ι → MvPolynomial σ K) (Q : MvPolynomial σ K) (k d : ℕ)
    (hk : ∀ i ∈ S, (LieAlgebra.ad K UN x ^ k) (u i) = 0) (hdk : d ≤ k)
    (lam : σ → K) (q : ℕ) (hq : MvPolynomial.aeval lam Q = (q : K))
    (hkq : k ≤ q) (ν : H →ₗ[K] K) (y : UN) (hyw : y ∈ negativeWeightFiber H Δ ν)
    (hy : y * x ^ q = x ^ (q + d) * ∑ i ∈ S, (MvPolynomial.aeval lam (p i)) • u i) :
    MvPolynomial.aeval lam
      (quotientFamilyCoefficient x u (ell.comp (negativeWeightProjection H Δ ν)) S p Q k d) = ell y := by
  let : NoZeroDivisors UN := BGG.enveloping_noZeroDivisors
  rw [quotientFamilyCoefficient_specialize x hx u (ell.comp (negativeWeightProjection H Δ ν))
    S p Q k d hk hdk lam q hq hkq y hy]
  change ell (negativeWeightProjection H Δ ν y) = ell y
  rw [negativeWeightProjection_eq_self H Δ ν hyw]

/-- A homogeneous negative vector is recovered by the finite set of coefficients in its weight fiber. -/
theorem negativeWeightFiber_sum (ν : H →ₗ[K] K) {u : UN}
    (hu : u ∈ negativeWeightFiber H Δ ν) :
    (∑ w : RaisingWords H Δ ν,
      (orderedMonomialBasis (negativeRootBasis H Δ)).repr u w.val •
        orderedMonomialBasis (negativeRootBasis H Δ) w.val) = u := by
  classical
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w,hw,rfl⟩ := hu
    rw [Finset.sum_eq_single (⟨w,hw⟩ : RaisingWords H Δ ν)]
    · simp only [Basis.repr_self, Finsupp.single_eq_same, one_smul]
    · intro v hv hne
      have hval : w ≠ v.val := by
        intro he
        apply hne
        exact Subtype.ext he.symm
      simp only [Basis.repr_self, Finsupp.single_apply, ite_eq_right hval, zero_smul]
    · simp
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib, hx, hy]
  | smul r x _ hx =>
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hx]

end BGG.Verma




