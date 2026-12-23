import BGG.Verma.ShapovalovElementTransfer
import BGG.Verma.ShapovalovElementWeight
import BGG.Verma.ShapovalovElementNormalization

/-! Actual polynomial reflection families in their prescribed negative-weight fibers. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
attribute [local instance] lieRingModule lieModule
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "P" => MvPolynomial Δ.support K

/-- The actual negative simple generator is ad-nilpotent already inside the negative Lie algebra. -/
theorem negativeSimple_ad_nilpotent_negative (i : Δ.support) :
    IsNilpotent (LieAlgebra.ad K (nNeg H Δ) (Center.negativeSimple H Δ i)) := by
  obtain ⟨k,hk⟩ := negativeSimple_ad_nilpotent H Δ i
  have he (m : ℕ) (z : nNeg H Δ) :
      (((LieAlgebra.ad K (nNeg H Δ) (Center.negativeSimple H Δ i))^m) z : L) =
        ((LieAlgebra.ad K L ((generatorBasis H Δ).f i))^m) (z : L) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change ⁅(generatorBasis H Δ).f i,
        (((LieAlgebra.ad K (nNeg H Δ) (Center.negativeSimple H Δ i))^m) z : L)⁆ = _
      rw [ih]
      rfl
  refine ⟨k, ?_⟩
  apply LinearMap.ext
  intro z
  apply Subtype.val_injective
  rw [he, hk]
  rfl

/-- Consequently the actual negative enveloping algebra admits every needed finite adjoint cutoff. -/
theorem negativeSimple_inner_ad_negative_locally_nilpotent (i : Δ.support) (u : UN) :
    ∃ k : ℕ, (LieAlgebra.ad K UN
      (UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i))^k) u = 0 := by
  obtain ⟨k,hk⟩ := negativeSimple_ad_nilpotent_negative H Δ i
  apply BGG.enveloping_induction (C := fun u => ∃ k : ℕ,
    (LieAlgebra.ad K UN (UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i))^k) u = 0)
    ?_ ?_ ?_ ?_ u
  · intro r
    refine ⟨1, ?_⟩
    simp only [pow_one, LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket]
    exact sub_eq_zero.mpr (Algebra.commutes r _).symm
  · intro y
    refine ⟨k, ?_⟩
    rw [Enveloping.inner_ad_pow_iota, hk, LinearMap.zero_apply, map_zero]
  · intro a b ha hb
    exact Enveloping.inner_ad_locally_nilpotent_mul _ a b ha hb
  · intro a b ha hb
    exact Enveloping.end_locally_nilpotent_add _ a b ha hb

/-- A single cutoff works for the finite coefficient family and exceeds the root displacement. -/
theorem negativeSimple_family_ad_cutoff {ι : Type*} (i : Δ.support)
    (S : Finset ι) (u : ι → UN) (d : ℕ) :
    ∃ k : ℕ, d ≤ k ∧ ∀ j ∈ S,
      (LieAlgebra.ad K UN (UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i))^k) (u j) = 0 := by
  classical
  choose t ht using (fun j => negativeSimple_inner_ad_negative_locally_nilpotent H Δ i (u j))
  refine ⟨d+S.sup t, Nat.le_add_right _ _, ?_⟩
  intro j hj
  exact Enveloping.end_pow_apply_eq_zero_of_le _ (ht j)
    ((Finset.le_sup hj).trans (Nat.le_add_left _ _))


/-- The reflected family uses a fixed division map followed by the actual target-weight projection. -/
def reflectedCoefficientFamily {ι : Type*} (i : Δ.support) (S : Finset ι)
    (u : ι → UN) (p : ι → P) (Q : P) (k d : ℕ) (ν : H →ₗ[K] K) :
    RaisingWords H Δ ν → P := fun w =>
  quotientFamilyCoefficient (UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i)) u
    ((negativeCoefficient H Δ w.val).comp (negativeWeightProjection H Δ ν)) S p Q k d

/-- All coefficients together recover the actual quotient, with no residual off-weight terms. -/
theorem reflectedCoefficientFamily_specialize {ι : Type*} (i : Δ.support) (S : Finset ι)
    (u : ι → UN) (p : ι → P) (Q : P) (k d : ℕ) (ν : H →ₗ[K] K)
    (hk : ∀ j ∈ S, (LieAlgebra.ad K UN
      (UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i))^k) (u j) = 0)
    (hdk : d ≤ k) (c : Δ.support → K) (q : ℕ) (hq : MvPolynomial.aeval c Q = (q : K))
    (hkq : k ≤ q) (y : UN) (hyw : y ∈ negativeWeightFiber H Δ ν)
    (hy : y * (UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i))^q =
      (UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i))^(q+d) *
        ∑ j ∈ S, MvPolynomial.aeval c (p j) • u j) :
    (∑ w : RaisingWords H Δ ν,
      MvPolynomial.aeval c (reflectedCoefficientFamily H Δ i S u p Q k d ν w) •
        orderedMonomialBasis (negativeRootBasis H Δ) w.val) = y := by
  classical
  have he (w : RaisingWords H Δ ν) := quotientFamilyCoefficient_projected H Δ
    (UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i))
    (negativeSimple_iota_ne_zero H Δ i) u (negativeCoefficient H Δ w.val) S p Q k d
    hk hdk c q hq hkq ν y hyw hy
  calc
    _ = ∑ w : RaisingWords H Δ ν, negativeCoefficient H Δ w.val y •
        orderedMonomialBasis (negativeRootBasis H Δ) w.val := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [reflectedCoefficientFamily, he w]
    _ = y := negativeWeightFiber_sum H Δ ν hyw

/-- A Verma morphism's cyclic image has exactly its source-minus-target negative weight. -/
theorem hom_generator_negativeWeightFiber (lam μ : H →ₗ[K] K)
    (f : Space H Δ μ →ₗ[U] Space H Δ lam) :
    pbwEquiv H Δ lam (f (generator H Δ μ)) ∈ negativeWeightFiber H Δ (μ-lam) := by
  apply pbwEquiv_mem_negativeWeightFiber H Δ lam (μ-lam)
  rw [LieModule.mem_weightSpace]
  intro h
  change UniversalEnvelopingAlgebra.ι K (h : L) • f (generator H Δ μ) = _
  rw [← map_smul, HighestWeightQuotient.cartan_generator]
  have hw : lam+(μ-lam) = μ := by abel
  rw [hw]
  exact (f.restrictScalars K).map_smul _ _


/-- The fixed polynomial construction recovers the actual reflected singular vector and
preserves coefficient-one leading normalization.  All source data come from the lower-root
induction; the output polynomial family is the explicit family defined above. -/
theorem reflectedCoefficientFamily_actual_normalized {ι : Type*} (i : Δ.support) (S : Finset ι)
    (u : ι → UN) (p : ι → P) (Q : P) (k d : ℕ) (ν : H →ₗ[K] K)
    (hk : ∀ j ∈ S, (LieAlgebra.ad K UN
      (UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i))^k) (u j) = 0)
    (hdk : d ≤ k) (c : Δ.support → K) (n : ℕ)
    (hq : MvPolynomial.aeval c Q = ((n+1 : ℕ) : K)) (hkn : k ≤ n+1)
    (lam μ : H →ₗ[K] K) (hweight : μ = lam+ν)
    (hlam : lam ((generatorBasis H Δ).h' i) = (n : K))
    (hμ : μ ((generatorBasis H Δ).h' i) = ((n+d : ℕ) : K))
    (f : Space H Δ μ →ₗ[U] Space H Δ lam) (hf : f ≠ 0)
    (hfam : pbwEquiv H Δ lam (f (generator H Δ μ)) = ∑ j ∈ S, MvPolynomial.aeval c (p j) • u j)
    (v : List (nNeg H Δ)) (hv : 0 < v.length)
    (hnorm : (∑ j ∈ S, MvPolynomial.aeval c (p j) • u j)-generatorWord v ∈
      wordFiltration (negativeRootBasis H Δ) (v.length-1)) :
    let ν' := ν-(d : K) • (generatorBasis H Δ).baseSupp i
    ∃ g : Space H Δ (μ-((n+d+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i) →ₗ[U]
        Space H Δ (lam-((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i),
      g ≠ 0 ∧
      (∑ w : RaisingWords H Δ ν',
        MvPolynomial.aeval c (reflectedCoefficientFamily H Δ i S u p Q k d ν' w) •
          orderedMonomialBasis (negativeRootBasis H Δ) w.val) =
        pbwEquiv H Δ _ (g (generator H Δ _)) ∧
      ((∑ w : RaisingWords H Δ ν',
        MvPolynomial.aeval c (reflectedCoefficientFamily H Δ i S u p Q k d ν' w) •
          orderedMonomialBasis (negativeRootBasis H Δ) w.val) -
        (UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i))^d * generatorWord v) ∈
          wordFiltration (negativeRootBasis H Δ) (d+v.length-1) := by
  dsimp only
  obtain ⟨g,hg,he⟩ := exists_shapovalov_reflection_identity H Δ lam μ i n (n+d) hlam hμ f hf
  have hw : (μ-((n+d+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i) -
      (lam-((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i) =
        ν-(d : K) • (generatorBasis H Δ).baseSupp i := by
    rw [hweight]
    simp only [Nat.cast_add, Nat.cast_one, add_smul]
    abel
  have hyw := hom_generator_negativeWeightFiber H Δ _ _ g
  rw [hw] at hyw
  have he' : pbwEquiv H Δ _ (g (generator H Δ _)) *
      (UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i))^(n+1) =
      (UniversalEnvelopingAlgebra.ι K (Center.negativeSimple H Δ i))^((n+1)+d) *
        ∑ j ∈ S, MvPolynomial.aeval c (p j) • u j := by
    simpa only [Nat.add_right_comm, hfam] using he
  have hspec := reflectedCoefficientFamily_specialize H Δ i S u p Q k d
    (ν-(d : K) • (generatorBasis H Δ).baseSupp i) hk hdk c (n+1) hq hkn _ hyw he'
  refine ⟨g,hg,hspec,?_⟩
  rw [hspec]
  apply reflection_identity_normalization (negativeRootBasis H Δ)
    (Center.negativeSimple H Δ i) ?_ _ _ (generatorWord v) v.length d (n+1)
    hv (generatorWord_mem_filtration _ v) hnorm he'
  intro hz
  exact negativeSimple_iota_ne_zero H Δ i (by rw [hz,map_zero])

end BGG.Verma


