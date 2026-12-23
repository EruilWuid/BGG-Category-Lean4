import BGG.Verma.FiniteWeightDiagram
import Mathlib.Analysis.Convex.Hull

/-! The convex hull description of weights, using the rational affine structure
on the ambient weight group. -/
noncomputable section
namespace BGG.Verma.WeightDiagram
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight
open BGG.Weight.RationalWeylInvariantForm BGG.Verma.FiniteSimpleRationalNorm
open scoped Classical
attribute [local instance] BGG.Verma.FiniteSimpleRationalNorm.weightRat
  BGG.Verma.FiniteSimpleRationalNorm.cartanRat
universe u
variable {K L : Type u} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local notation "Φ" => rootSystem H
local notation "Q" => rationalPairing H
local notation "B" => RationalRootBaseTransport.base (rootSystem H) Δ
local notation "Wt" => H →ₗ[K] K
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "roots" => fun i : Δ.support => RootPairing.root (rootSystem H) i
local notation "comb" => positiveCombination (k := K) (roots)
local notation "LEw" => WeightLE (k := K) (roots)
local notation "intWt" => Center.IntegralWeight H Δ
local notation "ratWt" => rationalWeight H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

/-- Rational convex hull of all ordinary Weyl translates of a weight. -/
def hull (lam : Wt) : Set (Wt) := convexHull ℚ (Set.range (fun w : W => w • lam))

/-- Every Weyl translate of a point of the hull stays in the hull. -/
theorem hull_smul (lam μ : Wt) (h : μ ∈ hull H lam) (w : W) : w • μ ∈ hull H lam := by
  let f := w.val.weightEquiv.toLinearMap.restrictScalars ℚ
  let S := Set.range (fun u : W => u • lam)
  have hf : f '' S ⊆ S := by
    rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨w*u,mul_smul w u lam⟩
  have hm : f μ ∈ f '' convexHull ℚ S := ⟨μ,h,rfl⟩
  rw [f.image_convexHull] at hm
  exact convexHull_mono hf hm

private theorem convex_lower {E : Type*} [AddCommGroup E] [Module ℚ E] {S : Set E}
    (hS : Convex ℚ S) {x a : E} (hx : x ∈ S) {n : ℕ} (hn : 0 < n) (hy : x - n • a ∈ S) :
    x - a ∈ S := by
  have hq : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have h₀ : (0 : ℚ) < n := by exact_mod_cast hn
  have h₁ : 0 ≤ 1-(n : ℚ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hq)
  have he := hS hx hy h₁ (inv_pos.mpr h₀).le (sub_add_cancel _ _)
  rw [smul_sub,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ h₀.ne',
    ← add_sub_assoc,← add_smul,sub_add_cancel,one_smul] at he
  exact he

/-- One lowering in a positive integral simple direction lies on the segment
from the current point to its reflection. -/
theorem hull_lower (lam ν : Wt) (h : ν ∈ hull H lam)
    (i : Δ.support) (n : ℕ) (hn : 0 < n) (he : ν ((generatorBasis H Δ).h' i) = (n : K)) :
    ν - (Φ).root i ∈ hull H lam := by
  let s := weylSimple H Δ i
  have hs : s • ν = ν - n • (Φ).root i := by
    have hc : (Φ).coroot i = (generatorBasis H Δ).h' i :=
      (Subtype.ext (generatorBasis_h H Δ i)).symm
    change (RootPairing.Equiv.reflection (Φ) i) • ν = _
    rw [RootPairing.Equiv.reflection_smul,RootPairing.reflection_apply]
    simp only [RootPairing.coroot',LinearMap.flip_apply,rootSystem_toLinearMap_apply,hc,he,
      Nat.cast_smul_eq_nsmul]
  exact convex_lower (convex_convexHull ℚ (Set.range (fun u : W => u • lam)))
    h hn (hs ▸ hull_smul H lam ν h s)

/-- The simple-root coordinate of a root-lattice vector extends to a rational
linear functional on the whole ambient weight space. -/
theorem exists_coordinate (i : Δ.support) :
    ∃ f : (Wt) →ₗ[ℚ] ℚ, ∀ c : Δ.support →₀ ℕ, f (comb c) = (c i : ℚ) := by
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℚ (show (1 : K) ≠ 0 from one_ne_zero)
  let f := g.comp ((Δ.toWeightBasis.coord i).restrictScalars ℚ)
  have hroot (j : Δ.support) : f ((Φ).root j) = if j = i then 1 else 0 := by
    change g (Δ.toWeightBasis.coord i ((Φ).root j)) = _
    rw [← Δ.toWeightBasis_apply j, Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
    split <;> simp [hg]
  refine ⟨f,?_⟩
  intro c
  rw [positiveCombination_eq_finite_sum,map_sum]
  simp only [Nat.cast_smul_eq_nsmul,map_nsmul,hroot]
  simp

/-- Every point of the hull lies below the dominant vertex in any rational
coordinate which is nonnegative on the positive root cone. -/
theorem hull_coord_le (lam μ : Wt) (hl : DominantIntegral H Δ lam) (hm : μ ∈ hull H lam)
    (i : Δ.support) (f : (Wt) →ₗ[ℚ] ℚ) (hf : ∀ c, f (comb c) = (c i : ℚ)) :
    f μ ≤ f lam := by
  apply convexHull_min (s := Set.range (fun w : W => w • lam))
    (t := {x | f x ≤ f lam}) _ (convex_halfSpace_le f.isLinear (f lam)) hm
  rintro _ ⟨w,rfl⟩
  let g : Center.simpleReflectionGroup H Δ := ⟨w.val,by
    rw [Center.simpleReflectionGroup_eq_weylGroup]; exact w.property⟩
  obtain ⟨c,hc⟩ := Center.dominantIntegral_weylBounded H Δ _ hl g
  change f (g • lam) ≤ f lam
  rw [← sub_nonneg,← map_sub,hc,hf]
  positivity

/-- If an integral-cone point lies in the hull then so does its dominant
representative, and this representative is again below the highest weight
in the integral root order. -/
theorem dominant_le_of_hull (lam μ : Wt) (hl : DominantIntegral H Δ lam)
    (hle : LEw μ lam) (hm : μ ∈ hull H lam)
    (w : W) (hw : DominantIntegral H Δ (w • μ)) : LEw (w • μ) lam := by
  obtain ⟨c,hc⟩ := hle
  let g : Center.simpleReflectionGroup H Δ := ⟨(w⁻¹).val,by
    rw [Center.simpleReflectionGroup_eq_weylGroup]; exact (w⁻¹).property⟩
  have hμ : LEw μ (w • μ) := by
    have h := Center.dominantIntegral_weylBounded H Δ _ hw g
    change LEw (w⁻¹ • (w • μ)) (w • μ) at h
    rwa [inv_smul_smul] at h
  obtain ⟨d,hd⟩ := hμ
  have hdc : d ≤ c := by
    intro i
    obtain ⟨f,hf⟩ := exists_coordinate H Δ i
    have hh := hull_coord_le H Δ lam _ hl (hull_smul H lam μ hm w) i f hf
    have hq : (d i : ℚ) ≤ (c i : ℚ) := by
      rw [← hf,← hf,← hd,← hc,map_sub,map_sub]
      exact sub_le_sub hh le_rfl
    exact_mod_cast hq
  refine ⟨c-d,?_⟩
  apply add_right_cancel (b := comb d)
  rw [← map_add,tsub_add_cancel_of_le hdc,← hc,← hd]
  abel

attribute [local instance] simpleLieRingModule simpleLieModule

/-- For the actual finite simple module the weights are exactly the integral
root-order points below the highest weight in the rational Weyl polytope. -/
theorem occurs_iff_mem_hull [IsAlgClosed K] (lam μ : Wt) (hl : DominantIntegral H Δ lam) :
    weightCharacter (M := SimpleQuotient H Δ lam) μ ≠ 0 ↔
      LEw μ lam ∧ μ ∈ hull H lam := by
  constructor
  · intro hv
    have hlo : LEw μ lam := by
      by_contra hn
      exact hv (simple_character_eq_zero_of_not_le H Δ lam μ hn)
    obtain ⟨w,hd,hle⟩ := (occurs_iff_dominant_orbit H Δ lam μ hl).mp hv
    have hlh : lam ∈ hull H lam :=
      subset_convexHull ℚ _ ⟨1,one_smul _ _⟩
    have hh := descent H Δ (fun ν => ν ∈ hull H lam)
      (fun ν _ h => hull_lower H Δ lam ν h) (w • μ) hd lam
      (Center.integralWeight_of_dominantIntegral H Δ hl) hle hlh
    refine ⟨hlo,?_⟩
    simpa only [inv_smul_smul] using hull_smul H lam _ hh w⁻¹
  · rintro ⟨hle,hm⟩
    have hi := Center.integralWeight_of_weightLE H Δ
      (Center.integralWeight_of_dominantIntegral H Δ hl) hle
    obtain ⟨g,hg⟩ := Center.exists_dominantIntegral_in_weyl_orbit H Δ hi
    let w : W := ⟨g.val,Center.simpleReflectionGroup_le_weylGroup H Δ g.property⟩
    exact (occurs_iff_dominant_orbit H Δ lam μ hl).mpr
      ⟨w,hg,dominant_le_of_hull H Δ lam μ hl hle hm w hg⟩

end BGG.Verma.WeightDiagram
