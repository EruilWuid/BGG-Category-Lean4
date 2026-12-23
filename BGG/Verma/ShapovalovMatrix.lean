import BGG.Verma.ShapovalovForm
import BGG.Verma.Character
import BGG.Center.CartanCoordinates
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Actual finite PBW weight-space matrices and specialization of their determinants.
The product formula for these determinants is a later theorem, not an input here. -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
attribute [local instance] lieRingModule lieModule
local notation "W" => PBW.OrderedWord (finrank K (nNeg H Δ))

/-- Ordered PBW words of a fixed negative-root weight; independent of the highest weight. -/
abbrev WeightWords (ν : H →ₗ[K] K) := {w : W // negativeWordWeight H Δ w.val = ν}

instance weightWordsFinite (ν : H →ₗ[K] K) : Finite (WeightWords H Δ ν) :=
  negativePartition_finite H Δ ν

instance weightWordsFintype (ν : H →ₗ[K] K) : Fintype (WeightWords H Δ ν) :=
  Fintype.ofFinite _

/-- The selected word vectors span precisely the weight space of weight μ+ν. -/
theorem weightWordSpan_eq (μ ν : H →ₗ[K] K) :
    Submodule.span K (Set.range (fun w : WeightWords H Δ ν => monomialBasis H Δ μ w.val)) =
      (LieModule.weightSpace (Space H Δ μ) (μ+ν)).toSubmodule := by
  rw [weightSpace_eq_span_basis (monomialBasis H Δ μ) (monomialWeight H Δ μ)
    (monomialBasis_weight H Δ μ)]
  congr 1
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨w.val, ?_, rfl⟩
    change μ + negativeWordWeight H Δ w.val.val = μ+ν
    rw [w.property]
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨w,add_left_cancel hw⟩,rfl⟩

/-- Restrict the actual PBW basis to one finite weight fiber. -/
def weightWordBasis (μ ν : H →ₗ[K] K) :
    Basis (WeightWords H Δ ν) K (LieModule.weightSpace (Space H Δ μ) (μ+ν)) :=
  (Basis.span ((monomialBasis H Δ μ).linearIndependent.comp _ Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (weightWordSpan_eq H Δ μ ν))

@[simp] theorem weightWordBasis_coe (μ ν : H →ₗ[K] K) (w : WeightWords H Δ ν) :
    ((weightWordBasis H Δ μ ν w : LieModule.weightSpace (Space H Δ μ) (μ+ν)) : Space H Δ μ) =
      monomialBasis H Δ μ w.val := by
  simp only [weightWordBasis, Basis.map_apply, Basis.span_apply]
  rfl

/-- The universal Shapovalov matrix uses actual negative PBW words and U(h)-valued pairing. -/
def shapovalovMatrix (ν : H →ₗ[K] K) :
    Matrix (WeightWords H Δ ν) (WeightWords H Δ ν) (UniversalEnvelopingAlgebra K H) :=
  fun i j => Shapovalov.universalPairing H Δ (negativeWord H Δ i.val.val) (negativeWord H Δ j.val.val)

theorem shapovalovMatrix_symmetric (ν : H →ₗ[K] K) :
    (shapovalovMatrix H Δ ν).transpose = shapovalovMatrix H Δ ν := by
  ext i j
  exact Shapovalov.universalPairing_symmetric H Δ _ _

/-- The Verma form on monomials is the weight evaluation of the universal PBW pairing. -/
theorem shapovalovBilin_monomial (μ : H →ₗ[K] K) (i j : W) :
    shapovalovBilin H Δ μ (monomialBasis H Δ μ i) (monomialBasis H Δ μ j) =
      Center.cartanEvaluation H Δ μ
        (Shapovalov.universalPairing H Δ (negativeWord H Δ i.val) (negativeWord H Δ j.val)) := by
  rw [monomialBasis_apply, monomialBasis_apply]
  change Shapovalov.scalarPairing H Δ μ (negativeWord H Δ i.val * 1)
    (negativeWord H Δ j.val * 1) = _
  simp only [mul_one, Shapovalov.scalarPairing_apply]

/-- The scalar Gram matrix is defined on the actual finite Verma weight space. -/
def weightShapovalovMatrix (μ ν : H →ₗ[K] K) : Matrix (WeightWords H Δ ν) (WeightWords H Δ ν) K :=
  LinearMap.BilinForm.toMatrix (weightWordBasis H Δ μ ν)
    ((shapovalovBilin H Δ μ).restrict
      (LieModule.weightSpace (Space H Δ μ) (μ+ν)).toSubmodule)

set_option backward.isDefEq.respectTransparency false in
/-- Entrywise Cartan evaluation is exactly the Gram matrix of the actual weight-space form. -/
theorem shapovalovMatrix_specialize (μ ν : H →ₗ[K] K) :
    (shapovalovMatrix H Δ ν).map (Center.cartanEvaluation H Δ μ) =
      weightShapovalovMatrix H Δ μ ν := by
  ext i j
  simp only [Matrix.map_apply, weightShapovalovMatrix, LinearMap.BilinForm.toMatrix_apply]
  change Center.cartanEvaluation H Δ μ (shapovalovMatrix H Δ ν i j) =
    shapovalovBilin H Δ μ (weightWordBasis H Δ μ ν i) (weightWordBasis H Δ μ ν j)
  rw [weightWordBasis_coe, weightWordBasis_coe]
  exact (shapovalovBilin_monomial H Δ μ i.val j.val).symm

/-- The actual universal weight determinant; no factorization or nonvanishing is assumed. -/
def shapovalovDeterminant (ν : H →ₗ[K] K) : UniversalEnvelopingAlgebra K H :=
  letI := Center.cartanEnvelopingCommRing H Δ
  (shapovalovMatrix H Δ ν).det

/-- Universal determinant evaluation equals the determinant of the actual Verma Gram matrix. -/
theorem shapovalovDeterminant_specialize (μ ν : H →ₗ[K] K) :
    Center.cartanEvaluation H Δ μ (shapovalovDeterminant H Δ ν) =
      (weightShapovalovMatrix H Δ μ ν).det := by
  letI := Center.cartanEnvelopingCommRing H Δ
  change Center.cartanEvaluation H Δ μ ((shapovalovMatrix H Δ ν).det) = _
  rw [AlgHom.map_det]
  change ((shapovalovMatrix H Δ ν).map (Center.cartanEvaluation H Δ μ)).det = _
  rw [shapovalovMatrix_specialize]

/-- The evaluated determinant is nonzero exactly when the weight-space form is nondegenerate. -/
theorem shapovalovDeterminant_ne_zero_iff (μ ν : H →ₗ[K] K) :
    Center.cartanEvaluation H Δ μ (shapovalovDeterminant H Δ ν) ≠ 0 ↔
      ((shapovalovBilin H Δ μ).restrict
        (LieModule.weightSpace (Space H Δ μ) (μ+ν)).toSubmodule).Nondegenerate := by
  rw [shapovalovDeterminant_specialize]
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (weightWordBasis H Δ μ ν)).symm

/-- On a fixed weight, testing the form against that same weight detects the full radical. -/
theorem weight_mem_maximal_iff (μ χ : H →ₗ[K] K)
    (v : LieModule.weightSpace (Space H Δ μ) χ) :
    (v : Space H Δ μ) ∈ maximalSubmodule H Δ μ ↔
      ∀ w : LieModule.weightSpace (Space H Δ μ) χ, shapovalovBilin H Δ μ v w = 0 := by
  rw [← shapovalovForm_radical, IsContravariant.mem_radical]
  constructor
  · intro h w
    exact h w
  · intro h
    have hz : shapovalovBilin H Δ μ v = 0 := by
      apply (monomialBasis H Δ μ).ext
      intro w
      by_cases he : monomialWeight H Δ μ w = χ
      · exact h ⟨monomialBasis H Δ μ w, by
          rw [LieModule.mem_weightSpace]
          intro x
          simpa only [he] using monomialBasis_weight H Δ μ w x⟩
      · exact (shapovalovForm H Δ μ).root_weight_orthogonal H Δ χ
          (monomialWeight H Δ μ w) (Ne.symm he) v (monomialBasis H Δ μ w)
          v.property ((LieModule.mem_weightSpace _ _).mpr (monomialBasis_weight H Δ μ w))
    intro w
    exact LinearMap.congr_fun hz w

/-- A weight Gram determinant is nonzero exactly when that weight misses the maximal submodule. -/
theorem shapovalovDeterminant_ne_zero_iff_weight_radical (μ ν : H →ₗ[K] K) :
    Center.cartanEvaluation H Δ μ (shapovalovDeterminant H Δ ν) ≠ 0 ↔
      ∀ v : LieModule.weightSpace (Space H Δ μ) (μ+ν),
        (v : Space H Δ μ) ∈ maximalSubmodule H Δ μ → v = 0 := by
  rw [shapovalovDeterminant_ne_zero_iff]
  constructor
  · intro h v hv
    exact h.1 v ((weight_mem_maximal_iff H Δ μ (μ+ν) v).mp hv)
  · intro h
    have hl : ((shapovalovBilin H Δ μ).restrict
        (LieModule.weightSpace (Space H Δ μ) (μ+ν)).toSubmodule).SeparatingLeft := by
      intro v hv
      exact h v ((weight_mem_maximal_iff H Δ μ (μ+ν) v).mpr hv)
    refine ⟨hl, ?_⟩
    intro v hv
    apply hl v
    intro w
    exact (shapovalovBilin_symmetric H Δ μ v w).trans (hv w)

/-- The actual Verma module is simple exactly when its canonical maximal submodule vanishes. -/
theorem maximalSubmodule_eq_bot_iff_simple (μ : H →ₗ[K] K) :
    maximalSubmodule H Δ μ = ⊥ ↔ IsSimpleModule (UniversalEnvelopingAlgebra K L) (Space H Δ μ) := by
  constructor
  · intro h
    rw [isSimpleModule_iff]
    refine { eq_bot_or_eq_top := ?_ }
    intro Q
    by_cases hQ : Q = ⊤
    · exact Or.inr hQ
    · exact Or.inl (le_antisymm (h ▸ le_sSup hQ) bot_le)
  · intro h
    letI := h
    exact (eq_bot_or_eq_top (maximalSubmodule H Δ μ)).resolve_right
      (maximalSubmodule_isCoatom H Δ μ).ne_top

/-- Simplicity is detected by all actual finite weight-space determinants.
This is a Gram criterion, not the unproved positive-root product formula. -/
theorem simple_iff_shapovalovDeterminants (μ : H →ₗ[K] K) :
    IsSimpleModule (UniversalEnvelopingAlgebra K L) (Space H Δ μ) ↔
      ∀ ν : H →ₗ[K] K, Center.cartanEvaluation H Δ μ (shapovalovDeterminant H Δ ν) ≠ 0 := by
  rw [← maximalSubmodule_eq_bot_iff_simple]
  constructor
  · intro h ν
    apply (shapovalovDeterminant_ne_zero_iff_weight_radical H Δ μ ν).mpr
    intro v hv
    apply Subtype.ext
    simpa [h] using hv
  · intro h
    apply le_antisymm ?_ bot_le
    intro v hv
    change v = 0
    let Q := maximalSubmodule H Δ μ
    let QH : LieSubmodule K H (Space H Δ μ) :=
      { Q.restrictScalars K with
        lie_mem := fun {x w} hw => Q.smul_mem (UniversalEnvelopingAlgebra.ι K (x:L)) hw }
    have hw : v ∈ ⨆ χ : H →ₗ[K] K,
        (LieModule.weightSpace (Space H Δ μ) χ).toSubmodule := by
      rw [LieSubmodule.iSup_toSubmodule_eq_top.mpr (weightSemisimple H Δ μ)]
      trivial
    obtain ⟨f,hf,hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hw
    have hs' : ∑ χ ∈ f.support, f χ = v := hs
    have hc := weight_component_mem QH f.support f (fun χ _ => hf χ) (by rw [hs']; exact hv)
    have hzero (χ : H →ₗ[K] K) (hχ : χ ∈ f.support) : f χ = 0 := by
      have he : μ + (χ-μ) = χ := by abel
      let w : LieModule.weightSpace (Space H Δ μ) (μ+(χ-μ)) := ⟨f χ, he.symm ▸ hf χ⟩
      have hwzero := (shapovalovDeterminant_ne_zero_iff_weight_radical H Δ μ (χ-μ)).mp
        (h (χ-μ)) w (hc χ hχ)
      exact congrArg Subtype.val hwzero
    rw [← hs']
    exact Finset.sum_eq_zero hzero

end BGG.Verma
