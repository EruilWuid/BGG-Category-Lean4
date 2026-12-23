import BGG.Center.VermaCharacter
import Mathlib.Algebra.Lie.Sl2

/-! Simple-root singular vectors and their central-character consequence. -/
noncomputable section
namespace BGG.Center
open Module LieModule LieAlgebra.IsKilling
open BGG.Lie.RootTriangular BGG.PBW
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Verma.lieRingModule Verma.lieModule
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

/-- The negative simple-root generator as an element of the actual negative subalgebra. -/
def negativeSimple (i : Δ.support) : nNeg H Δ :=
  ⟨(generatorBasis H Δ).f i, LieSubalgebra.subset_lieSpan (Set.mem_range_self i)⟩

/-- Iterate the simple lowering operator on the Verma generator. -/
def lowerVector (i : Δ.support) (n : ℕ) : Verma.Space H Δ μ :=
  ((LieModule.toEnd K L (Verma.Space H Δ μ) ((generatorBasis H Δ).f i)) ^ n) (Verma.generator H Δ μ)

@[simp] theorem lowerVector_zero (i : Δ.support) : lowerVector H Δ μ i 0 = Verma.generator H Δ μ := rfl

theorem lowerVector_succ (i : Δ.support) (n : ℕ) :
    lowerVector H Δ μ i (n+1) = ⁅(generatorBasis H Δ).f i, lowerVector H Δ μ i n⁆ := by
  simp [lowerVector, pow_succ', Module.End.mul_apply]

theorem lowerVector_eq_pow_smul (i : Δ.support) (n : ℕ) :
    lowerVector H Δ μ i n =
      UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).f i) ^ n • Verma.generator H Δ μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lowerVector_succ, ih]
    change UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).f i) •
      (UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).f i) ^ n • Verma.generator H Δ μ) = _
    rw [← mul_smul, pow_succ']

/-- PBW and the domain theorem make every power of a lowering generator nonzero. -/
theorem lowerVector_ne_zero (i : Δ.support) (n : ℕ) : lowerVector H Δ μ i n ≠ 0 := by
  have : IsDomain (UniversalEnvelopingAlgebra K (nNeg H Δ)) := BGG.enveloping_isDomain
  have hi : UniversalEnvelopingAlgebra.ι K (negativeSimple H Δ i) ≠ 0 := by
    intro hz
    have he : negativeSimple H Δ i = 0 := by
      apply BGG.PBW.iota_injective_of_basis (Module.finBasis K (nNeg H Δ))
      simpa only [map_zero] using hz
    have hf : (generatorBasis H Δ).f i = 0 := congrArg Subtype.val he
    exact ((generatorBasis H Δ).sl2 i).f_ne_zero hf
  have he : lowerVector H Δ μ i n = (Verma.pbwEquiv H Δ μ).symm
      (UniversalEnvelopingAlgebra.ι K (negativeSimple H Δ i) ^ n) := by
    rw [Verma.pbwEquiv_symm_apply, map_pow, envelopingMap_iota, lowerVector_eq_pow_smul]
    rfl
  rw [he]
  intro hz
  apply pow_ne_zero n hi
  apply (Verma.pbwEquiv H Δ μ).symm.injective
  simpa only [map_zero] using hz

/-- The Verma generator is primitive for every distinguished simple-root sl₂ triple. -/
theorem generator_primitive (i : Δ.support) :
    ((generatorBasis H Δ).sl2 i).HasPrimitiveVectorWith (Verma.generator H Δ μ)
      (μ ((generatorBasis H Δ).h' i)) where
  ne_zero := Verma.generator_ne_zero H Δ μ
  lie_h := HighestWeightQuotient.cartan_generator H (nPos H Δ) μ ((generatorBasis H Δ).h' i)
  lie_e := HighestWeightQuotient.positive_generator H (nPos H Δ) μ
    ⟨(generatorBasis H Δ).e i, LieSubalgebra.subset_lieSpan (Set.mem_range_self i)⟩

/-- The simple raising operator kills the expected integral-wall vector. -/
theorem raise_lowerVector_wall (i : Δ.support) (n : ℕ)
    (hμ : μ ((generatorBasis H Δ).h' i) = (n : K)) :
    ⁅(generatorBasis H Δ).e i, lowerVector H Δ μ i (n+1)⁆ = 0 := by
  have ht := (generator_primitive H Δ μ i).lie_e_pow_succ_toEnd_f n
  simpa only [lowerVector, hμ, sub_self, mul_zero, zero_smul] using ht

/-- All other simple raising operators commute through the lowering power. -/
theorem raise_lowerVector_ne (i j : Δ.support) (hij : j ≠ i) (n : ℕ) :
    ⁅(generatorBasis H Δ).e j, lowerVector H Δ μ i n⁆ = 0 := by
  induction n with
  | zero => exact (generator_primitive H Δ μ j).lie_e
  | succ n ih =>
    rw [lowerVector_succ, leibniz_lie, (generatorBasis H Δ).lie_e_f_ne j i hij,
      zero_lie, ih, lie_zero, add_zero]

/-- Every Cartan element records the full simple-root weight shift. -/
theorem lowerVector_weight (i : Δ.support) (n : ℕ) (h : H) :
    ⁅(h : L), lowerVector H Δ μ i n⁆ =
      (μ h - (n : K) * (generatorBasis H Δ).baseSupp i h) • lowerVector H Δ μ i n := by
  induction n with
  | zero => simpa using HighestWeightQuotient.cartan_generator H (nPos H Δ) μ h
  | succ n ih =>
    have hf : ⁅(h : L), (generatorBasis H Δ).f i⁆ =
        -((generatorBasis H Δ).baseSupp i h) • (generatorBasis H Δ).f i := by
      have hh := (generatorBasis H Δ).baseSupp_apply_smul_f i h
      change (generatorBasis H Δ).baseSupp i h • (generatorBasis H Δ).f i =
        -⁅(h : L), (generatorBasis H Δ).f i⁆ at hh
      simpa only [neg_neg, neg_smul] using congrArg (fun x : L => -x) hh.symm
    rw [lowerVector_succ, leibniz_lie, hf, smul_lie, ih, lie_smul, ← add_smul]
    congr 1
    push_cast
    ring

/-- The complete positive-root subalgebra kills the integral-wall vector. -/
theorem positive_lowerVector_wall (i : Δ.support) (n : ℕ)
    (hμ : μ ((generatorBasis H Δ).h' i) = (n : K)) (x : nPos H Δ) :
    ⁅(x : L), lowerVector H Δ μ i (n+1)⁆ = 0 := by
  have hx : (x : L) ∈ LieSubalgebra.lieSpan K L (Set.range (generatorBasis H Δ).e) := x.property
  generalize hxv : (x : L) = y at hx ⊢
  clear hxv x
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    by_cases hij : j = i
    · subst j; exact raise_lowerVector_wall H Δ μ i n hμ
    · exact raise_lowerVector_ne H Δ μ i j hij (n+1)
  | zero => exact zero_lie _
  | add x y _ _ hx hy => rw [add_lie, hx, hy, add_zero]
  | smul r x _ hx => rw [smul_lie, hx, smul_zero]
  | lie x y _ _ hx hy => rw [lie_lie, hx, hy, lie_zero, lie_zero, sub_zero]

/-- The singular vector has the simple dot-reflected highest weight on an integral wall. -/
theorem lowerVector_isHighestWeight (i : Δ.support) (n : ℕ)
    (hμ : μ ((generatorBasis H Δ).h' i) = (n : K)) :
    HighestWeightQuotient.IsHighestWeight H (nPos H Δ)
      (μ - ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i)
      (lowerVector H Δ μ i (n+1)) := by
  constructor
  · intro x; exact positive_lowerVector_wall H Δ μ i n hμ x
  · intro h
    exact lowerVector_weight H Δ μ i (n+1) h

/-- A genuine Verma homomorphism on every nonnegative integral simple-root wall. -/
def reflectionVermaHom (i : Δ.support) (n : ℕ)
    (hμ : μ ((generatorBasis H Δ).h' i) = (n : K)) :
    Verma.Space H Δ (μ - ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i) →ₗ[UniversalEnvelopingAlgebra K L]
      Verma.Space H Δ μ :=
  HighestWeightQuotient.lift H (nPos H Δ) _ (lowerVector_isHighestWeight H Δ μ i n hμ)

@[simp] theorem reflectionVermaHom_generator (i : Δ.support) (n : ℕ)
    (hμ : μ ((generatorBasis H Δ).h' i) = (n : K)) :
    reflectionVermaHom H Δ μ i n hμ
      (Verma.generator H Δ (μ - ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i)) =
        lowerVector H Δ μ i (n+1) :=
  HighestWeightQuotient.lift_generator _ _ _ _

/-- Nonzero singular vectors force equality of central characters on the integral walls. -/
theorem centralCharacter_simple_integral (i : Δ.support) (n : ℕ)
    (hμ : μ ((generatorBasis H Δ).h' i) = (n : K))
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    centralCharacter H Δ μ z =
      centralCharacter H Δ (μ - ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i) z := by
  let ν := μ - ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i
  let f := reflectionVermaHom H Δ μ i n hμ
  have he := congrArg f (central_smul_generator H Δ ν z)
  rw [map_smul] at he
  have hm := (f.restrictScalars K).map_smul (centralCharacter H Δ ν z) (Verma.generator H Δ ν)
  change f (_ • _) = _ • f _ at hm
  rw [hm] at he
  change z.val • (f (Verma.generator H Δ ν)) =
    centralCharacter H Δ ν z • f (Verma.generator H Δ ν) at he
  rw [show f (Verma.generator H Δ ν) = lowerVector H Δ μ i (n+1) from
    reflectionVermaHom_generator H Δ μ i n hμ,
    central_smul H Δ μ] at he
  exact (smul_left_injective K (lowerVector_ne_zero H Δ μ i (n+1))) he

end BGG.Center




