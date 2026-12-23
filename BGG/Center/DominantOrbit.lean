import BGG.Center.ChevalleyWeights
import BGG.Verma.Dominant
import Mathlib.Order.Preorder.Finite

noncomputable section
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Integral weights are integral on the actual simple coroot basis. -/
def IntegralWeight (μ : H →ₗ[K] K) : Prop :=
  ∀ i : Δ.support, ∃ z : ℤ, μ ((generatorBasis H Δ).h' i) = (z : K)

/-- A simple generator of the actual Weyl group. -/
def simpleWeyl (i : Δ.support) : simpleReflectionGroup H Δ :=
  ⟨RootPairing.Equiv.reflection (rootSystem H) i,
    Subgroup.subset_closure (Set.mem_range_self i)⟩

theorem simpleWeyl_smul (i : Δ.support) (μ : H →ₗ[K] K) :
    simpleWeyl H Δ i • μ = μ - μ ((generatorBasis H Δ).h' i) • (rootSystem H).root i := by
  change (RootPairing.Equiv.reflection (rootSystem H) i) • μ = _
  rw [RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply]
  have hc : (rootSystem H).coroot i = (generatorBasis H Δ).h' i :=
    (Subtype.ext (generatorBasis_h H Δ i)).symm
  simp only [RootPairing.coroot', LinearMap.flip_apply, rootSystem_toLinearMap_apply, hc]

theorem simpleWeyl_smul_coroot (i j : Δ.support) (μ : H →ₗ[K] K) :
    (simpleWeyl H Δ i • μ) ((generatorBasis H Δ).h' j) =
      μ ((generatorBasis H Δ).h' j) - μ ((generatorBasis H Δ).h' i) *
        ((generatorBasis H Δ).A i j : K) := by
  rw [simpleWeyl_smul, ← generatorBasis_baseSupp H Δ i]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    (generatorBasis H Δ).baseSupp_apply_h']

theorem integralWeight_simpleWeyl (i : Δ.support) {μ : H →ₗ[K] K}
    (hμ : IntegralWeight H Δ μ) : IntegralWeight H Δ (simpleWeyl H Δ i • μ) := by
  intro j
  obtain ⟨zi, hi⟩ := hμ i
  obtain ⟨zj, hj⟩ := hμ j
  refine ⟨zj - zi * (generatorBasis H Δ).A i j, ?_⟩
  rw [simpleWeyl_smul_coroot, hi, hj, Int.cast_sub, Int.cast_mul]

theorem simpleWeyl_smul_involutive (i : Δ.support) (μ : H →ₗ[K] K) :
    simpleWeyl H Δ i • (simpleWeyl H Δ i • μ) = μ := by
  change (RootPairing.Equiv.reflection (rootSystem H) i) •
    ((RootPairing.Equiv.reflection (rootSystem H) i) • μ) = μ
  simp only [RootPairing.Equiv.reflection_smul, RootPairing.reflection_same]

/-- The integral weight lattice is stable under the full simple-reflection group. -/
theorem integralWeight_weyl_iff (g : simpleReflectionGroup H Δ) (μ : H →ₗ[K] K) :
    IntegralWeight H Δ (g • μ) ↔ IntegralWeight H Δ μ := by
  rcases g with ⟨g,hg⟩
  change IntegralWeight H Δ (g • μ) ↔ IntegralWeight H Δ μ
  induction hg using Subgroup.closure_induction generalizing μ with
  | mem g hg =>
    obtain ⟨i,rfl⟩ := hg
    change IntegralWeight H Δ (simpleWeyl H Δ i • μ) ↔ IntegralWeight H Δ μ
    constructor
    · intro h
      simpa only [simpleWeyl_smul_involutive] using integralWeight_simpleWeyl H Δ i h
    · exact integralWeight_simpleWeyl H Δ i
  | one => simp
  | mul x y hx hy ihx ihy => rw [mul_smul, ihx, ihy]
  | inv x hx ih =>
    have he := ih (x⁻¹ • μ)
    simpa only [smul_inv_smul] using he.symm

/-- Every integral Weyl orbit has a dominant integral representative, obtained
by maximizing the root order on the finite orbit. -/
theorem exists_dominantIntegral_in_weyl_orbit {μ : H →ₗ[K] K}
    (hμ : IntegralWeight H Δ μ) :
    ∃ g : simpleReflectionGroup H Δ, DominantIntegral H Δ (g • μ) := by
  classical
  let := rootWeightOrder Δ
  let S : Set (H →ₗ[K] K) := Set.range (fun g : simpleReflectionGroup H Δ => g • μ)
  have hS : S.Finite := Set.finite_range _
  obtain ⟨ν, hν, hmax⟩ := hS.exists_maximal ⟨μ, 1, one_smul _ _⟩
  obtain ⟨g, rfl⟩ := hν
  refine ⟨g, ?_⟩
  intro i
  obtain ⟨z,hz⟩ := (integralWeight_weyl_iff H Δ g μ).mpr hμ i
  by_cases hnon : 0 ≤ z
  · exact ⟨z.toNat, hz.trans (by rw [← Int.cast_natCast, Int.toNat_of_nonneg hnon])⟩
  · have hneg : z < 0 := lt_of_not_ge hnon
    have hncast : (((-z).toNat : ℕ) : K) = -(z : K) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]
    have hle : g • μ ≤ simpleWeyl H Δ i • (g • μ) := by
      refine ⟨Finsupp.single i (-z).toNat, ?_⟩
      rw [positiveCombination_single, simpleWeyl_smul, hz, hncast]
      rw [neg_smul]
      abel
    have hmem : simpleWeyl H Δ i • (g • μ) ∈ S :=
      ⟨simpleWeyl H Δ i * g, mul_smul _ _ _⟩
    have heq := le_antisymm (hmax hmem hle) hle
    have he : (z : K) • (rootSystem H).root i = 0 := by
      rw [simpleWeyl_smul, hz] at heq
      exact sub_eq_self.mp heq
    have hz0 : (z : K) = 0 :=
      (smul_eq_zero.mp he).resolve_right (Δ.linearIndepOn_root.ne_zero i.property)
    have hzInt : z = 0 := by exact_mod_cast hz0
    exact False.elim (ne_of_lt hneg hzInt)

/-- The full Weyl orbit lies below a fixed bound in the root order. -/
def WeylBounded (Λ ν : H →ₗ[K] K) : Prop :=
  ∀ g : simpleReflectionGroup H Δ,
    WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) (g • ν) Λ

theorem weylBounded_smul {Λ ν : H →ₗ[K] K} (hν : WeylBounded H Δ Λ ν)
    (g : simpleReflectionGroup H Δ) : WeylBounded H Δ Λ (g • ν) := by
  intro h
  simpa only [mul_smul] using hν (h * g)

theorem weylBounded_le {Λ ν : H →ₗ[K] K} (hν : WeylBounded H Δ Λ ν) :
    WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) ν Λ := by
  simpa only [one_smul] using hν 1

/-- The dominant representative of a bounded integral orbit is still bounded.
If the orbit does not contain the upper bound, the representative is strictly below it. -/
theorem exists_dominantIntegral_bounded_representative {Λ ν : H →ₗ[K] K}
    (hint : IntegralWeight H Δ ν) (hb : WeylBounded H Δ Λ ν) :
    ∃ g : simpleReflectionGroup H Δ,
      DominantIntegral H Δ (g • ν) ∧ WeylBounded H Δ Λ (g • ν) ∧
      ((∀ h : simpleReflectionGroup H Δ, h • ν ≠ Λ) → g • ν ≠ Λ) := by
  obtain ⟨g, hg⟩ := exists_dominantIntegral_in_weyl_orbit H Δ hint
  exact ⟨g, hg, weylBounded_smul H Δ hb g, fun h => h g⟩

/-- Actual finite descent for Weyl-bounded weights. The finiteness is a theorem
of the root system, not an extra hypothesis on the set of weights. -/
theorem weylBounded_induction (Λ : H →ₗ[K] K) (P : (H →ₗ[K] K) → Prop)
    (hstep : ∀ ν, WeylBounded H Δ Λ ν →
      (∀ η, WeylBounded H Δ Λ η →
        WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) η ν →
        η ≠ ν → P η) → P ν)
    {ν : H →ₗ[K] K} (hν : WeylBounded H Δ Λ ν) : P ν := by
  let := rootWeightOrder Δ
  have hw := (finite_weyl_bounded_weights H Δ Λ).isWF
  apply hw.induction hν
  intro y hy ih
  exact hstep y hy (fun z hz hle hne => ih z hz (lt_of_le_of_ne hle hne))

/-- Dominant integral weights belong to the integral weight lattice. -/
theorem integralWeight_of_dominantIntegral {μ : H →ₗ[K] K}
    (hμ : DominantIntegral H Δ μ) : IntegralWeight H Δ μ := by
  intro i
  obtain ⟨n, hn⟩ := hμ i
  exact ⟨n, hn.trans (Int.cast_natCast n).symm⟩

theorem integralWeight_sub {μ ν : H →ₗ[K] K}
    (hμ : IntegralWeight H Δ μ) (hν : IntegralWeight H Δ ν) :
    IntegralWeight H Δ (μ - ν) := by
  intro i
  obtain ⟨m, hm⟩ := hμ i
  obtain ⟨n, hn⟩ := hν i
  exact ⟨m-n, by simp only [LinearMap.sub_apply, hm, hn, Int.cast_sub]⟩

theorem integralWeight_positiveCombination (c : Δ.support →₀ ℕ) :
    IntegralWeight H Δ (positiveCombination (k := K)
      (fun i : Δ.support => (rootSystem H).root i) c) := by
  classical
  induction c using Finsupp.induction with
  | zero => intro i; exact ⟨0, by simp⟩
  | @single_add i n c hi hn ih =>
    intro j
    obtain ⟨z, hz⟩ := ih j
    refine ⟨(n : ℤ) * (generatorBasis H Δ).A i j + z, ?_⟩
    rw [map_add, positiveCombination_single]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hz, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ← generatorBasis_baseSupp H Δ i, (generatorBasis H Δ).baseSupp_apply_h']

/-- All weights below an integral highest weight remain integral. -/
theorem integralWeight_of_weightLE {μ ν : H →ₗ[K] K}
    (hμ : IntegralWeight H Δ μ)
    (hle : WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) ν μ) :
    IntegralWeight H Δ ν := by
  obtain ⟨c, hc⟩ := hle
  have h := integralWeight_sub H Δ hμ (integralWeight_positiveCombination H Δ c)
  rw [← hc, sub_sub_cancel] at h
  exact h

/-- Descent restricted to dominant integral representatives of the finite bounded set. -/
theorem dominant_weylBounded_induction (Λ : H →ₗ[K] K)
    (P : (H →ₗ[K] K) → Prop)
    (hstep : ∀ ν, DominantIntegral H Δ ν → WeylBounded H Δ Λ ν →
      (∀ η, DominantIntegral H Δ η → WeylBounded H Δ Λ η →
        WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) η ν →
        η ≠ ν → P η) → P ν)
    {ν : H →ₗ[K] K} (hν : WeylBounded H Δ Λ ν)
    (hd : DominantIntegral H Δ ν) : P ν := by
  apply weylBounded_induction H Δ Λ (fun ξ => DominantIntegral H Δ ξ → P ξ) _ hν hd
  intro ξ hξ ih hdξ
  exact hstep ξ hdξ hξ (fun η hdη hbη hle hne => ih η hbη hle hne hdη)

end BGG.Center





