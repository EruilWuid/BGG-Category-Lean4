import BGG.CategoryO.TranslationRootCosetDominant
import BGG.CategoryO.BGGReciprocity
import BGG.Verma.StrongLinkage
import BGG.Verma.RootEmbeddingDensity

/-! A Verma module is projective exactly at a dominant shifted weight (§3.11). -/
noncomputable section
namespace BGG.CategoryO
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical

universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Φ" => rootSystem H
local notation "Wt" => H →ₗ[K] K
local notation "ρ" => Center.rho H Δ
local notation "coverAt" => ProjectiveClassification.P H Δ
local notation "M" => vermaObject H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- If a Verma module is projective, its canonical simple quotient exhibits
it as the projective cover of its own head. -/
theorem projective_verma_iso_cover (lam : Wt) (hp : Projective (M lam)) :
    Nonempty (M lam ≅ coverAt lam) := by
  let B := Verma.maximalSubmodule H Δ lam
  let C : FiniteLengthProjectiveCover.Cover H Δ (NativeVermaExtensions.simpleObj H Δ lam) :=
    { P := M lam
      projective := hp
      q := ObjectProperty.homMk (ModuleCat.ofHom B.mkQ)
      surjective := B.mkQ_surjective
      essential := by
        intro X hX
        by_contra hn
        obtain ⟨x,hx⟩ := hX (Verma.simpleGenerator H Δ lam)
        have hle := Verma.proper_le_maximalSubmodule H Δ lam X hn
        have hz := (Submodule.Quotient.mk_eq_zero B).mpr (hle x.property)
        exact Verma.simpleGenerator_ne_zero H Δ lam (hx.symm.trans hz) }
  obtain ⟨e,_⟩ := C.unique H Δ (ProjectiveClassification.simpleCover H Δ lam)
  exact ⟨e⟩

/-- A projective Verma cannot embed into a distinct Verma. -/
theorem eq_of_projective_verma_embeds (lam μ : Wt) (hp : Projective (M lam))
    (he : Verma.Embeds H Δ lam μ) : lam = μ := by
  obtain ⟨e⟩ := projective_verma_iso_cover H Δ lam hp
  let g : (coverAt lam).obj ≃ₗ[U] Verma.Space H Δ lam :=
    ((categoryOInclusion K L H (nPos H Δ)).mapIso e.symm).toLinearEquiv
  let F : VermaFiltration («M» := (coverAt lam).obj) H Δ :=
    StandardFiltration.single (Δ := Verma.Space H Δ) lam g
  have hpos := Verma.characterMultiplicity_pos_of_embeds H Δ he
  change 0 < characterMultiplicity H Δ (NativeVermaExtensions.vermaObj H Δ μ).property lam at hpos
  rw [← Reciprocity.bgg_reciprocity H Δ lam μ F] at hpos
  have hn : 0 < Nat.card {i : Fin F.length // F.label i = μ} := by exact_mod_cast hpos
  obtain ⟨i,hi⟩ := Nat.card_pos_iff.mp hn |>.1
  exact hi

omit [IsAlgClosed K] in
/-- A negative integral shifted coroot value produces a proper larger Verma
by reflecting across the associated positive-root wall. -/
theorem exists_larger_verma_of_not_dominant (lam : Wt) (h : ¬ Verma.ShiftedDominant H Δ lam) :
    ∃ μ : Wt, lam ≠ μ ∧ Verma.Embeds H Δ lam μ := by
  unfold Verma.ShiftedDominant at h
  push Not at h
  obtain ⟨a,ha,z,hz,he⟩ := h
  let n := (-z).toNat
  have hn : 0 < n := by unfold n; omega
  have hcast : (z : K) = -(n : K) := by
    change (z : K) = -(((-z).toNat : ℕ) : K)
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg,neg_neg]
  let μ := lam + (n : K) • (Φ).root a
  have htwo : (Φ).root a ((Φ).coroot a) = 2 := by
    have hh := (Φ).coroot_root_two a
    simpa only [RootPairing.coroot',LinearMap.flip_apply,rootSystem_toLinearMap_apply] using hh
  have hμ : (μ + ρ) ((Φ).coroot a) = (n : K) := by
    unfold μ
    rw [add_right_comm,LinearMap.add_apply,he,hcast,LinearMap.smul_apply,htwo,smul_eq_mul]
    ring
  refine ⟨μ,?_,?_⟩
  · intro hEq
    have hnz := smul_ne_zero (Nat.cast_ne_zero.mpr hn.ne' : (n : K) ≠ 0) ((Φ).ne_zero a)
    exact hnz (add_left_cancel (show lam + (n : K) • (Φ).root a = lam + 0 from
      hEq.symm.trans (add_zero lam).symm))
  · have hE := Verma.embeds_positive_root H Δ μ a ha n hμ
    rw [show μ - (n : K) • (Φ).root a = lam from add_sub_cancel_right _ _] at hE
    exact hE

/-- The projectivity criterion in the entire category, for arbitrary weights. -/
theorem verma_projective_iff_shiftedDominant (lam : Wt) :
    Projective (M lam) ↔ Verma.ShiftedDominant H Δ lam := by
  constructor
  · intro hp
    by_contra hn
    obtain ⟨μ,hne,he⟩ := exists_larger_verma_of_not_dominant H Δ lam hn
    exact hne (eq_of_projective_verma_embeds H Δ lam μ hp he)
  · intro hd
    exact verma_projective_in_categoryO H Δ lam
      (TranslationRootCosetDominant.dot_maximal_of_shiftedDominant H Δ lam hd)

end BGG.CategoryO
