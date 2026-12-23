import BGG.Verma.ResolutionDiagonal
import BGG.Verma.ResolutionCovers

/-! Effect of diagonal conjugation on the actual scalars and exactness. -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma.ResolutionMaps
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open WeakBGGCanonicalBiproduct WeakBGGScalarMatrix BGG.Weight
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "len" => RootWords.length (rootSystem H) Δ
local notation "ℓ" => weylLength H Δ
local notation "w₀" => RootWords.longest (rootSystem H) Δ
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
variable (g : (rootSystem H).weylGroup → K) (hg : ∀ x, g x ≠ 0)
local notation "C" => term H Δ lam
local notation "S" => summand H Δ lam


variable (D : Differentials H Δ lam)

theorem coefficient_rescale {n : ℕ} (w : Layer H Δ (n+1)) (v : Layer H Δ n) :
    coefficient H Δ lam hlam (rescale H Δ lam g hg D) w v =
      coefficient H Δ lam hlam D w v * g (v.val*w₀) / g (w.val*w₀) := by
  apply smul_left_injective K (anchor_ne_zero H Δ lam hlam w.val)
  dsimp only
  rw [← anchor_part,part_rescale]
  apply LinearMap.ext
  intro z
  let f : Space H Δ (Center.dotAction H Δ w.val.val lam) →ₗ[U]
      Space H Δ (Center.dotAction H Δ v.val.val lam) := (part H Δ lam D w v).hom.hom
  change Space H Δ (Center.dotAction H Δ w.val.val lam) at z
  let a := anchor H Δ lam hlam v.val
  let x := g (w.val*w₀)
  let y := g (v.val*w₀)
  have he : a (f z) = coefficient H Δ lam hlam D w v • anchor H Δ lam hlam w.val z :=
    DFunLike.congr_fun (anchor_part H Δ lam hlam D w v) z
  change a (y • f (x⁻¹ • z)) =
    (coefficient H Δ lam hlam D w v * y / x) • anchor H Δ lam hlam w.val z
  have hf : f (x⁻¹ • z) = x⁻¹ • f z :=
    (f.restrictScalars K).map_smul _ _
  rw [hf, a.map_smul_of_tower, a.map_smul_of_tower,he,smul_smul,smul_smul]
  congr 1
  ring

theorem edge_rescale (x y : W) :
    edge H Δ lam hlam (rescale H Δ lam g hg D) x y =
      edge H Δ lam hlam D x y * g y / g x := by
  have ht : w₀*w₀ = 1 := by simpa only [RootWords.longest_inv] using inv_mul_cancel (w₀)
  by_cases h : len (x*w₀) = len (y*w₀) + 1
  · rw [edge_at H Δ lam hlam _ _ _ h rfl,edge_at H Δ lam hlam D _ _ h rfl,
      coefficient_rescale]
    simp only [mul_assoc,ht,mul_one]
  · simp only [edge,dite_eq_right h,zero_mul,zero_div]

def diagonalLinear (hg : ∀ x, g x ≠ 0) (n : ℕ) : (C n).obj ≃ₗ[U] (C n).obj :=
  ((categoryOInclusion K L H (nPos H Δ)).mapIso (diagonal H Δ lam g hg n)).toLinearEquiv

theorem conjugation_commutes (n : ℕ) :
    (rescale H Δ lam g hg D n).hom.hom.comp (diagonalLinear H Δ lam g hg (n+1)).toLinearMap =
      (diagonalLinear H Δ lam g hg n).toLinearMap.comp (D n).hom.hom :=
  congrArg (fun f => f.hom.hom) (intertwines H Δ lam g hg D n)

theorem exact_rescale (hD : ExactAbove H Δ lam D) :
    ExactAbove H Δ lam (rescale H Δ lam g hg D) := by
  intro n
  exact Function.Exact.of_ladder_linearEquiv_of_exact
    (conjugation_commutes H Δ lam g hg D (n+1))
    (conjugation_commutes H Δ lam g hg D n) (hD n)

theorem exact_augmentation (ht : g w₀ = 1) {M : Type*} [AddCommGroup M] [Module U M]
    (a : (C 0).obj →ₗ[U] M) (ha : Function.Exact (D 0).hom.hom a) :
    Function.Exact (rescale H Δ lam g hg D 0).hom.hom a := by
  have he : (diagonalLinear H Δ lam g hg 0).toLinearMap = LinearMap.id :=
    congrArg (fun f => f.hom.hom) (diagonal_zero H Δ lam g hg ht)
  apply Function.Exact.of_ladder_linearEquiv_of_exact (e₃ := LinearEquiv.refl U M)
    (conjugation_commutes H Δ lam g hg D 0) _ ha
  rw [he]
  rfl

end BGG.Verma.ResolutionMaps
