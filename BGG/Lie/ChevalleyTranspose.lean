import BGG.Lie.ChevalleyExistence
import BGG.Center.HarishChandra

/-! The actual Chevalley transpose exchanges the two nilpotent factors and
fixes the Cartan enveloping factor, with augmentation preserved. -/
noncomputable section
namespace BGG.Chevalley
open LieAlgebra LieAlgebra.IsKilling MulOpposite
open BGG.Lie.RootTriangular BGG.PBW BGG.Center
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  (Δ : (rootSystem H).Base)

/-- Transpose carries the negative nilpotent Lie algebra into the positive one. -/
theorem rootAntiInvolution_mem_nPos {x : L} (hx : x ∈ nNeg H Δ) :
    (rootAntiInvolution H Δ).toLinearMap x ∈ nPos H Δ := by
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [rootAntiInvolution_f]
    exact LieSubalgebra.subset_lieSpan (Set.mem_range_self i)
  | zero => simp
  | add x y hx hy ihx ihy => simpa using (nPos H Δ).add_mem ihx ihy
  | smul c x hx ih => simpa using (nPos H Δ).smul_mem c ih
  | lie x y hx hy ihx ihy =>
    rw [(rootAntiInvolution H Δ).map_lie]
    exact (nPos H Δ).lie_mem ihy ihx

/-- Transpose carries the positive nilpotent Lie algebra into the negative one. -/
theorem rootAntiInvolution_mem_nNeg {x : L} (hx : x ∈ nPos H Δ) :
    (rootAntiInvolution H Δ).toLinearMap x ∈ nNeg H Δ := by
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [rootAntiInvolution_e]
    exact LieSubalgebra.subset_lieSpan (Set.mem_range_self i)
  | zero => simp
  | add x y hx hy ihx ihy => simpa using (nNeg H Δ).add_mem ihx ihy
  | smul c x hx ih => simpa using (nNeg H Δ).smul_mem c ih
  | lie x y hx hy ihx ihy =>
    rw [(rootAntiInvolution H Δ).map_lie]
    exact (nNeg H Δ).lie_mem ihy ihx

/-- The negative enveloping factor transposes to a positive factor of equal augmentation. -/
theorem rootTranspose_negative (x : UniversalEnvelopingAlgebra K (nNeg H Δ)) :
    ∃ y : UniversalEnvelopingAlgebra K (nPos H Δ),
      unop ((rootAntiInvolution H Δ).envelopingHom (envelopingMap (nNeg H Δ).incl x)) =
        envelopingMap (nPos H Δ).incl y ∧ augmentation y = augmentation x := by
  induction x using BGG.enveloping_induction with
  | hscalar r =>
    exact ⟨algebraMap K _ r, by simp, by simp⟩
  | hlie x =>
    refine ⟨UniversalEnvelopingAlgebra.ι K
      ⟨(rootAntiInvolution H Δ).toLinearMap x, rootAntiInvolution_mem_nPos H Δ x.property⟩, ?_, by simp only [augmentation_iota]⟩
    simp only [envelopingMap_iota, LieSubalgebra.coe_incl,
      BGG.LieAntiInvolution.envelopingHom_ι, unop_op]
  | hmul a b ha hb =>
    obtain ⟨a', ha', ea⟩ := ha
    obtain ⟨b', hb', eb⟩ := hb
    refine ⟨b' * a', ?_, ?_⟩
    · simp only [map_mul, unop_mul, ha', hb']
    · simp only [map_mul, ea, eb, mul_comm]
  | hadd a b ha hb =>
    obtain ⟨a', ha', ea⟩ := ha
    obtain ⟨b', hb', eb⟩ := hb
    refine ⟨a' + b', ?_, ?_⟩
    · simp only [map_add, unop_add, ha', hb']
    · simp only [map_add, ea, eb]

/-- The positive enveloping factor transposes to a negative factor of equal augmentation. -/
theorem rootTranspose_positive (x : UniversalEnvelopingAlgebra K (nPos H Δ)) :
    ∃ y : UniversalEnvelopingAlgebra K (nNeg H Δ),
      unop ((rootAntiInvolution H Δ).envelopingHom (envelopingMap (nPos H Δ).incl x)) =
        envelopingMap (nNeg H Δ).incl y ∧ augmentation y = augmentation x := by
  induction x using BGG.enveloping_induction with
  | hscalar r =>
    exact ⟨algebraMap K _ r, by simp, by simp⟩
  | hlie x =>
    refine ⟨UniversalEnvelopingAlgebra.ι K
      ⟨(rootAntiInvolution H Δ).toLinearMap x, rootAntiInvolution_mem_nNeg H Δ x.property⟩, ?_, by simp only [augmentation_iota]⟩
    simp only [envelopingMap_iota, LieSubalgebra.coe_incl,
      BGG.LieAntiInvolution.envelopingHom_ι, unop_op]
  | hmul a b ha hb =>
    obtain ⟨a', ha', ea⟩ := ha
    obtain ⟨b', hb', eb⟩ := hb
    refine ⟨b' * a', ?_, ?_⟩
    · simp only [map_mul, unop_mul, ha', hb']
    · simp only [map_mul, ea, eb, mul_comm]
  | hadd a b ha hb =>
    obtain ⟨a', ha', ea⟩ := ha
    obtain ⟨b', hb', eb⟩ := hb
    refine ⟨a' + b', ?_, ?_⟩
    · simp only [map_add, unop_add, ha', hb']
    · simp only [map_add, ea, eb]

include Δ in
/-- Elements of the Cartan enveloping factor commute in the ambient algebra. -/
theorem cartan_enveloping_commute (a b : UniversalEnvelopingAlgebra K H) :
    Commute (envelopingMap H.incl a) (envelopingMap H.incl b) := by
  let := (generatorBasis H Δ).isLieAbelian_cartan
  have hg (x y : H) : Commute (UniversalEnvelopingAlgebra.ι K (x : L))
      (UniversalEnvelopingAlgebra.ι K (y : L)) := by
    apply sub_eq_zero.mp
    change ⁅UniversalEnvelopingAlgebra.ι K (x : L), UniversalEnvelopingAlgebra.ι K (y : L)⁆ = 0
    rw [← LieHom.map_lie]
    have hxy : ⁅(x : L), (y : L)⁆ = 0 := by
      change (⁅x,y⁆ : H).val = 0
      rw [trivial_lie_zero H H]
      rfl
    rw [hxy, map_zero]
  have hgen (x : H) (u : UniversalEnvelopingAlgebra K H) :
      Commute (UniversalEnvelopingAlgebra.ι K (x : L)) (envelopingMap H.incl u) := by
    induction u using BGG.enveloping_induction with
    | hscalar r => simpa only [Commute, SemiconjBy, AlgHom.commutes] using (Algebra.commutes r _).symm
    | hlie y => simpa only [envelopingMap_iota, LieSubalgebra.coe_incl] using hg x y
    | hmul u v hu hv => simpa only [map_mul] using hu.mul_right hv
    | hadd u v hu hv => simpa only [map_add] using hu.add_right hv
  induction a using BGG.enveloping_induction with
  | hscalar r => simpa only [Commute, SemiconjBy, AlgHom.commutes] using Algebra.commutes r _
  | hlie x => simpa only [envelopingMap_iota, LieSubalgebra.coe_incl] using hgen x b
  | hmul u v hu hv => simpa only [map_mul] using hu.mul_left hv
  | hadd u v hu hv => simpa only [map_add] using hu.add_left hv

/-- The actual transpose fixes the entire Cartan enveloping factor pointwise. -/
@[simp] theorem rootTranspose_cartan (h : UniversalEnvelopingAlgebra K H) :
    unop ((rootAntiInvolution H Δ).envelopingHom (envelopingMap H.incl h)) =
      envelopingMap H.incl h := by
  induction h using BGG.enveloping_induction with
  | hscalar r => simp
  | hlie x =>
    simp only [envelopingMap_iota, LieSubalgebra.coe_incl,
      BGG.LieAntiInvolution.envelopingHom_ι, rootAntiInvolution_cartan, unop_op]
  | hmul a b ha hb =>
    simp only [map_mul, unop_mul, ha, hb]
    exact (cartan_enveloping_commute H Δ b a).eq
  | hadd a b ha hb => simp only [map_add, unop_add, ha, hb]

end BGG.Chevalley




