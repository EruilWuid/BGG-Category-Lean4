import BGG.Verma.BGGSyzygies
import BGG.Verma.BGGDualTermExt
import BGG.CategoryO.CoresolutionExtShift
import BGG.CategoryO.RegularProjectiveDimension
import BGG.Weight.WeylLongestComplement

/-! The Verma projective dimension follows from the dual of the actual BGG resolution. -/
noncomputable section
namespace BGG.BGGVermaDimension
open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular
open Verma.BGGSyzygies Verma.BGGDualTermExt
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
attribute [local instance] VermaHigherExtBounds.linkage_enoughProjectives
  VermaHigherExtBounds.linkage_hasExt
set_option maxHeartbeats 2400000

include hlam

/-- Ext in the Weyl length of an actual Verma to the dominant simple is nonzero. -/
theorem exists_ext_ne_zero (w : (rootSystem H).weylGroup) :
    ∃ e : Ext (source H Δ lam w) (NativeVermaExtensions.simpleObj H Δ lam)
      (Weight.weylLength H Δ w), e ≠ 0 := by
  rw [Weight.weylLength_eq_rootWords_length]
  let d := RootWords.length (rootSystem H) Δ w
  let τ := Chevalley.rootAntiInvolution H Δ
  let hτ := Chevalley.rootAntiInvolution_cartan H Δ
  let D := CategoryODuality.functor H Δ τ hτ
  let Z (j : ℕ) := D.obj (Opposite.op (cycleObj H Δ lam hlam j))
  let T := term H Δ τ hτ lam hlam
  let i (j : ℕ) : Z j ⟶ T j := D.map (toCycle H Δ lam hlam j).op
  let p (j : ℕ) : T j ⟶ Z (j+1) := D.map (includeCycle H Δ lam hlam j).op
  let S (j : ℕ) := ((row H Δ lam hlam j).op).map D
  have hs (j : ℕ) : (S j).ShortExact := (row_shortExact H Δ lam hlam j).op.map_of_exact D
  have hz (j : ℕ) : i j ≫ p j = 0 := (S j).zero
  have hm : Mono (i (d+1)) := (hs (d+1)).mono_f
  obtain ⟨f,hf⟩ := hom_on H Δ τ hτ lam hlam w
  obtain ⟨a,ha⟩ := CoresolutionExtShift.nonzero_of_isolated_hom
    (source H Δ lam w) Z T i p hz d
    (fun j _ => hs j) hm
    (fun j _ k => ext_positive H Δ τ hτ lam hlam j k w)
    (fun j hj => hom_off H Δ τ hτ lam hlam j w (Nat.ne_of_lt hj))
    (hom_off H Δ τ hτ lam hlam (d+1) w (by change d+1 ≠ d; omega))
    f hf
  let e : Z 0 ≅ NativeVermaExtensions.simpleObj H Δ lam :=
    StandardFiltrationCriterion.simpleDualIso H Δ τ hτ lam
  refine ⟨a.comp (Ext.mk₀ e.hom) (add_zero d), ?_⟩
  intro hn
  apply ha
  have h := congrArg (fun b => b.comp (Ext.mk₀ e.inv) (add_zero d)) hn
  simpa only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.hom_inv_id,
    Ext.comp_mk₀_id, Ext.zero_comp] using h

/-- Humphreys §6.9(a), with the same actual category O as the resolution. -/
theorem projectiveDimension_eq (w : (rootSystem H).weylGroup) :
    projectiveDimension (source H Δ lam w) = (Weight.weylLength H Δ w : ℕ) := by
  apply le_antisymm (RegularProjectiveDimension.verma_projectiveDimension_le H Δ lam hlam w)
  apply le_of_not_gt
  intro h
  letI : HasProjectiveDimensionLT (source H Δ lam w) (Weight.weylLength H Δ w) :=
    projectiveDimension_lt_iff.mp h
  obtain ⟨e,he⟩ := exists_ext_ne_zero H Δ lam hlam w
  exact he (e.eq_zero_of_hasProjectiveDimensionLT _ le_rfl)

end BGG.BGGVermaDimension
