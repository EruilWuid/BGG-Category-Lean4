import BGG.Verma.BottPositiveCohomologyCartan
import BGG.CategoryO.DominantExtConcentration

/-! The Bott comparison for a dominant-integral simple target, at every Weyl orbit label. -/

noncomputable section

namespace BGG.VermaExtDominantCohomology

open CategoryTheory CategoryTheory.Abelian LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.Verma Module
open scoped ModuleCat.Algebra
attribute [local instance] VermaHigherExtBounds.linkage_enoughProjectives VermaHigherExtBounds.linkage_hasExt

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)

local notation "W" => RootPairing.weylGroup (rootSystem H)
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

/-- The actual native Ext space from the orbit Verma to the dominant simple. -/
abbrev vermaExt (w : W) (n : ℕ) := Ext
  (NativeVermaExtensions.vermaObj H Δ (Center.dotAction H Δ w.val lam))
  (NativeVermaExtensions.simpleObj H Δ lam) n

/-- An actual Cartan weight space of ordinary positive nilradical cohomology. -/
abbrev weightSpace (μ : H →ₗ[K] K) (n : ℕ) :=
  letI := BottPositiveCohomologyCartan.cohomologyLieRing H Δ lam hlam n
  letI := BottPositiveCohomologyCartan.cohomologyLieModule H Δ lam hlam n
  LieModule.weightSpace (BottPositiveCohomology.PositiveCohomology H Δ lam n) μ

include hlam in
theorem finrank_ext (w : W) (n : ℕ) :
    finrank K (vermaExt H Δ lam w n) = if n = Weight.weylLength H Δ w then 1 else 0 :=
  DominantExt.rank H Δ lam hlam w n

theorem finrank_weight (w : W) (n : ℕ) :
    finrank K (weightSpace H Δ lam hlam (Center.dotAction H Δ w.val lam) n) =
      if n = Weight.weylLength H Δ w then 1 else 0 := by
  change finrank K (weightSpace H Δ lam hlam (Center.dotAction H Δ w.val lam) n) = _
  rw [show finrank K (weightSpace H Δ lam hlam (Center.dotAction H Δ w.val lam) n) =
      Nat.card {v : WeakBGGCanonicalBiproduct.Layer H Δ n //
        Center.dotAction H Δ v.val.val lam = Center.dotAction H Δ w.val lam} from
    BottPositiveCohomologyCartan.finrank_weightSpace H Δ lam hlam n (Center.dotAction H Δ w.val lam)]
  by_cases hn : n = Weight.weylLength H Δ w
  · rw [ite_eq_left hn]
    have hw : RootWords.length (rootSystem H) Δ w = n := by
      rw [← Weight.weylLength_eq_rootWords_length, hn]
    let v : WeakBGGCanonicalBiproduct.Layer H Δ n := ⟨w,hw⟩
    exact Nat.card_eq_one_iff_exists.mpr ⟨⟨v,rfl⟩, fun x =>
      Subtype.ext (Subtype.ext (Weight.dominant_weylDot_injective H Δ hlam x.property))⟩
  · rw [ite_eq_right hn]
    letI : IsEmpty {v : WeakBGGCanonicalBiproduct.Layer H Δ n //
        Center.dotAction H Δ v.val.val lam = Center.dotAction H Δ w.val lam} := ⟨fun v => by
      have hv := Weight.dominant_weylDot_injective H Δ hlam v.property
      have hp := v.val.property
      rw [hv, ← Weight.weylLength_eq_rootWords_length] at hp
      exact hn hp.symm⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- In the dominant-simple case the actual Ext space and the actual Bott weight space are
linearly equivalent. This equivalence is obtained from equality of dimensions. -/
def equiv (w : W) (n : ℕ) :
    vermaExt H Δ lam w n ≃ₗ[K] weightSpace H Δ lam hlam (Center.dotAction H Δ w.val lam) n := by
  letI := Fintype.ofFinite (WeakBGGCanonicalBiproduct.Layer H Δ n)
  let e := BottPositiveCohomologyCartan.coordinates H Δ lam hlam n
  letI : Module.Finite K (BottPositiveCohomology.PositiveCohomology H Δ lam n) :=
    Module.Finite.of_injective e.toLinearMap e.injective
  letI : Module.Finite K (vermaExt H Δ lam w n) :=
    ExtFinite.categoryO_ext_finite H Δ _ _ n
  exact LinearEquiv.ofFinrankEq _ _ ((finrank_ext H Δ lam hlam w n).trans
    (finrank_weight H Δ lam hlam w n).symm)

end BGG.VermaExtDominantCohomology
