import BGG.Enveloping.ContravariantForm
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-! Descent of actual symmetric contravariant forms to enveloping-module quotients. -/
noncomputable section
namespace BGG.ContravariantForm
open MulOpposite
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  {τ : LieAntiInvolution K L} (B : ContravariantForm (M := M) τ)
  (N : Submodule (UniversalEnvelopingAlgebra K L) M) (hN : N ≤ B.contravariant.radical)

include hN

/-- A submodule in the radical lies in the kernel of the first curried variable. -/
theorem quotient_left_kernel : N.restrictScalars K ≤ B.bilin.ker := by
  intro v hv
  apply LinearMap.ext
  intro w
  exact (B.contravariant.mem_radical v).mp (hN hv) w

/-- Symmetry supplies the corresponding kernel condition for the second variable. -/
theorem quotient_right_kernel : N.restrictScalars K ≤ B.bilin.flip.ker := by
  intro v hv
  apply LinearMap.ext
  intro w
  change B.bilin w v = 0
  rw [B.symmetric]
  exact (B.contravariant.mem_radical v).mp (hN hv) w

/-- The actual bilinear form on the quotient by an actual enveloping submodule. -/
def quotientBilin : LinearMap.BilinForm K (M ⧸ N) :=
  LinearMap.liftQ₂ (N.restrictScalars K) (N.restrictScalars K) B.bilin
    (B.quotient_left_kernel N hN) (B.quotient_right_kernel N hN)

@[simp] theorem quotientBilin_mk (v w : M) :
    B.quotientBilin N hN (N.mkQ v) (N.mkQ w) = B.bilin v w := rfl

theorem quotientBilin_symmetric (v w : M ⧸ N) :
    B.quotientBilin N hN v w = B.quotientBilin N hN w v := by
  obtain ⟨v, rfl⟩ := N.mkQ_surjective v
  obtain ⟨w, rfl⟩ := N.mkQ_surjective w
  exact B.symmetric v w

theorem quotientBilin_isContravariant : IsContravariant τ (B.quotientBilin N hN) := by
  intro u v w
  obtain ⟨v, rfl⟩ := N.mkQ_surjective v
  obtain ⟨w, rfl⟩ := N.mkQ_surjective w
  rw [← N.mkQ.map_smul, ← N.mkQ.map_smul, quotientBilin_mk, quotientBilin_mk]
  exact B.contravariant u v w

/-- The descended form, including proved symmetry and contravariance. -/
def quotient : ContravariantForm (M := M ⧸ N) τ where
  bilin := B.quotientBilin N hN
  symmetric := B.quotientBilin_symmetric N hN
  contravariant := B.quotientBilin_isContravariant N hN

@[simp] theorem quotient_mk (v w : M) :
    (B.quotient N hN).bilin (N.mkQ v) (N.mkQ w) = B.bilin v w := rfl

/-- A class is in the descended radical exactly when its representative is in the old radical. -/
theorem mk_mem_quotient_radical_iff (v : M) :
    N.mkQ v ∈ (B.quotient N hN).contravariant.radical ↔ v ∈ B.contravariant.radical := by
  simp only [IsContravariant.mem_radical]
  constructor
  · intro hv w
    exact hv (N.mkQ w)
  · intro hv w
    obtain ⟨w, rfl⟩ := N.mkQ_surjective w
    exact hv w

/-- The radical after descent is the image of the original radical. -/
theorem quotient_radical_eq_map :
    (B.quotient N hN).contravariant.radical = B.contravariant.radical.map N.mkQ := by
  ext v
  obtain ⟨v, rfl⟩ := N.mkQ_surjective v
  rw [B.mk_mem_quotient_radical_iff N hN]
  constructor
  · intro hv
    exact Submodule.mem_map.mpr ⟨v, hv, rfl⟩
  · rintro ⟨w, hw, he⟩
    have hw' := (B.mk_mem_quotient_radical_iff N hN w).mpr hw
    rw [he] at hw'
    exact (B.mk_mem_quotient_radical_iff N hN v).mp hw'

/-- The descended form is nondegenerate exactly when one quotients by the whole radical. -/
theorem quotient_nondegenerate_iff : (B.quotient N hN).bilin.Nondegenerate ↔ N = B.contravariant.radical := by
  constructor
  · intro h
    apply le_antisymm hN
    intro v hv
    have hz : N.mkQ v = 0 := h.1 _ ((B.quotient N hN).contravariant.mem_radical _ |>.mp
      ((B.mk_mem_quotient_radical_iff N hN v).mpr hv))
    exact (Submodule.Quotient.mk_eq_zero N).mp hz
  · intro he
    have hleft : (B.quotient N hN).bilin.SeparatingLeft := by
      intro v hv
      obtain ⟨v, rfl⟩ := N.mkQ_surjective v
      apply (Submodule.Quotient.mk_eq_zero N).mpr
      rw [he]
      exact (B.mk_mem_quotient_radical_iff N hN v).mp
        (((B.quotient N hN).contravariant.mem_radical _).mpr hv)
    refine ⟨hleft, ?_⟩
    intro v hv
    apply hleft v
    intro w
    rw [(B.quotient N hN).symmetric]
    exact hv w

omit hN in
/-- Quotienting by the radical always gives a nondegenerate symmetric contravariant form. -/
theorem radicalQuotient_nondegenerate :
    (B.quotient B.contravariant.radical le_rfl).bilin.Nondegenerate :=
  (B.quotient_nondegenerate_iff B.contravariant.radical le_rfl).mpr rfl

end BGG.ContravariantForm

