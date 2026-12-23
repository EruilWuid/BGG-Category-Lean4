import BGG.Jantzen.ActualFiltration
import BGG.Jantzen.SmithFiltration
import Mathlib.LinearAlgebra.Dual.Basis

/-! Orthogonality and the actual finite-weight divisibility lattice. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular MulOpposite
open scoped Pointwise
variable {K L A : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [CommRing A] [Algebra K A] (μ : H →ₗ[K] K) (t : A)

/-- Distinct actual deformed weight spaces are orthogonal, even over a coefficient ring with zero divisors. -/
theorem form_weight_orthogonal {ν ξ : H →ₗ[K] K} (hne : ν ≠ ξ)
    {x y : Space H Δ μ t} (hx : x ∈ weightSpace H Δ μ t ν)
    (hy : y ∈ weightSpace H Δ μ t ξ) : form H Δ μ t x y = 0 := by
  obtain ⟨h, hh⟩ := DFunLike.ne_iff.mp hne
  have he := form_contravariant H Δ μ t (UniversalEnvelopingAlgebra.ι K (h : L)) x y
  simp only [LieAntiInvolution.envelopingHom_ι, Chevalley.rootAntiInvolution_cartan,
    unop_op] at he
  change form H Δ μ t (cartanAction H Δ μ t h x) y =
    form H Δ μ t x (cartanAction H Δ μ t h y) at he
  rw [hx h, hy h, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at he
  have hz : (ν h - ξ h) • form H Δ μ t x y = 0 := by
    rw [← algebraMap_smul A, map_sub, smul_eq_mul]
    linear_combination he
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hh)

/-- A PBW vector belongs to its actual deformed weight space. -/
theorem monomial_mem_weightSpace (w : PBW.OrderedWord (finrank K (nNeg H Δ))) :
    monomialBasis H Δ μ t w ∈ weightSpace H Δ μ t (negativeWordWeight H Δ w.val) :=
  monomialBasis_weight H Δ μ t w

/-- Divisibility of a linear functional is tested on any basis, without finite rank. -/
theorem dvd_linearMap_iff_basis {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Basis ι R M) (f : M →ₗ[R] R) (d : R) :
    (∀ y, d ∣ f y) ↔ ∀ j, d ∣ f (b j) := by
  constructor
  · intro h j; exact h _
  · intro h y
    let S : Submodule R M :=
      { carrier := {z | d ∣ f z}
        zero_mem' := by simp
        add_mem' := by intro a c ha hc; simpa using dvd_add ha hc
        smul_mem' := by intro r z hz; simpa using dvd_mul_of_dvd_right hz r }
    have hs : Submodule.span R (Set.range b) ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact h j
    rw [b.span_eq] at hs
    exact hs (Submodule.mem_top)

/-- On one actual weight space, divisibility against that weight detects divisibility against the entire module. -/
theorem form_weight_dvd_iff (ν : H →ₗ[K] K) (x : weightSpace H Δ μ t ν) (d : A) :
    (∀ y : Space H Δ μ t, d ∣ form H Δ μ t x y) ↔
      ∀ y : weightSpace H Δ μ t ν, d ∣ weightForm H Δ μ t ν x y := by
  constructor
  · intro h y; exact h y
  · intro h
    apply (dvd_linearMap_iff_basis (monomialBasis H Δ μ t) (form H Δ μ t x) d).mpr
    intro w
    by_cases hw : negativeWordWeight H Δ w.val = ν
    · exact h ⟨monomialBasis H Δ μ t w, hw ▸ monomial_mem_weightSpace H Δ μ t w⟩
    · rw [form_weight_orthogonal H Δ μ t (Ne.symm hw) x.property
        (monomial_mem_weightSpace H Δ μ t w)]
      exact dvd_zero _

/-- The finite-weight adjoint is the actual restricted bilinear form as a map to the full dual. -/
def weightAdjoint (ν : H →ₗ[K] K) :
    weightSpace H Δ μ t ν →ₗ[A] Module.Dual A (weightSpace H Δ μ t ν) :=
  weightForm H Δ μ t ν

/-- The actual full divisibility lattice intersected with a weight is exactly the intrinsic Smith lattice. -/
theorem weight_mem_lattice_iff (ν : H →ₗ[K] K)
    (x : weightSpace H Δ μ (localParameter K) ν) (i : ℕ) :
    x ∈ BGG.Jantzen.lattice (N := Module.Dual (LocalRing K) (weightSpace H Δ μ (localParameter K) ν)) (weightAdjoint H Δ μ (localParameter K) ν) (localParameter K) i ↔
      (x : LocalSpace H Δ μ) ∈ coefficientLattice H Δ μ i := by
  classical
  letI := Fintype.ofFinite (WeightWords H Δ ν)
  change weightAdjoint H Δ μ (localParameter K) ν x ∈
    localParameter K ^ i • (⊤ : Submodule (LocalRing K) _) ↔ _
  rw [BGG.Jantzen.mem_smul_top_iff (weightBasis H Δ μ (localParameter K) ν).dualBasis (localParameter K ^ i) (weightAdjoint H Δ μ (localParameter K) ν x)]
  simp only [Basis.dualBasis_repr]
  change (∀ j, localParameter K ^ i ∣ weightForm H Δ μ (localParameter K) ν x
    (weightBasis H Δ μ (localParameter K) ν j)) ↔ _
  rw [← dvd_linearMap_iff_basis (weightBasis H Δ μ (localParameter K) ν)]
  exact (form_weight_dvd_iff H Δ μ (localParameter K) ν x (localParameter K ^ i)).symm


local instance : DecidableEq (H →ₗ[K] K) := Classical.decEq _

/-- The actual PBW projection onto one finite weight space. -/
def weightProjection (ν : H →ₗ[K] K) : Space H Δ μ t →ₗ[A] weightSpace H Δ μ t ν := by
  classical
  exact (monomialBasis H Δ μ t).constr A (fun w =>
    if h : negativeWordWeight H Δ w.val = ν then
      ⟨monomialBasis H Δ μ t w, h ▸ monomial_mem_weightSpace H Δ μ t w⟩ else 0)

/-- Projection selects precisely the PBW words of the chosen weight. -/
@[simp] theorem weightProjection_monomial (ν : H →ₗ[K] K)
    (w : PBW.OrderedWord (finrank K (nNeg H Δ))) :
    (weightProjection H Δ μ t ν (monomialBasis H Δ μ t w) : Space H Δ μ t) =
      if negativeWordWeight H Δ w.val = ν then monomialBasis H Δ μ t w else 0 := by
  classical
  simp only [weightProjection, Basis.constr_basis]
  split_ifs <;> rfl

/-- Projection is the identity on the actual weight space. -/
@[simp] theorem weightProjection_self (ν : H →ₗ[K] K) (x : weightSpace H Δ μ t ν) :
    weightProjection H Δ μ t ν x = x := by
  have he : (weightProjection H Δ μ t ν).comp (weightSpace H Δ μ t ν).subtype = LinearMap.id := by
    apply (weightBasis H Δ μ t ν).ext
    intro w
    apply Subtype.ext
    simp [weightBasis_coe, weightProjection_monomial, w.property]
  exact LinearMap.congr_fun he x

/-- Pairing a weight vector against the full module only sees its matching weight projection. -/
theorem form_weightProjection (ν : H →ₗ[K] K) (x : weightSpace H Δ μ t ν)
    (y : Space H Δ μ t) :
    weightForm H Δ μ t ν x (weightProjection H Δ μ t ν y) = form H Δ μ t x y := by
  have he : (weightForm H Δ μ t ν x).comp (weightProjection H Δ μ t ν) = form H Δ μ t x := by
    apply (monomialBasis H Δ μ t).ext
    intro w
    change form H Δ μ t x (weightProjection H Δ μ t ν (monomialBasis H Δ μ t w)) = _
    rw [weightProjection_monomial]
    split_ifs with h
    · rfl
    · rw [map_zero, form_weight_orthogonal H Δ μ t (Ne.symm h) x.property
        (monomial_mem_weightSpace H Δ μ t w)]
  exact LinearMap.congr_fun he y

/-- Actual projection takes the full divisibility lattice into the finite-weight Smith lattice. -/
theorem weightProjection_mem_lattice (ν : H →ₗ[K] K) (i : ℕ) {x : LocalSpace H Δ μ}
    (hx : x ∈ coefficientLattice H Δ μ i) :
    weightProjection H Δ μ (localParameter K) ν x ∈
      BGG.Jantzen.lattice (N := Module.Dual (LocalRing K) (weightSpace H Δ μ (localParameter K) ν))
        (weightAdjoint H Δ μ (localParameter K) ν) (localParameter K) i := by
  rw [weight_mem_lattice_iff]
  apply (form_weight_dvd_iff H Δ μ (localParameter K) ν _ _).mpr
  intro y
  change localParameter K ^ i ∣ form H Δ μ (localParameter K)
    (weightProjection H Δ μ (localParameter K) ν x) y
  rw [form_symmetric]
  change localParameter K ^ i ∣ weightForm H Δ μ (localParameter K) ν y
    (weightProjection H Δ μ (localParameter K) ν x)
  rw [form_weightProjection, form_symmetric]
  exact hx y

end BGG.Jantzen.Deformation




