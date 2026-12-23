import BGG.CategoryO.RelativeBorel
import BGG.CategoryO.ProjectiveTensor
import BGG.Enveloping.HomogeneousMaps

/-! The free CE terms as actual Borel representations with shifted Cartan weights. -/

noncomputable section

namespace BGG.RelativeBorelFreeCE

open LieAlgebra LieAlgebra.IsKilling BGG.Lie.RootTriangular CEAugmentation RelativeBorel
open scoped TensorProduct ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] CENegativeCartan.envelopingLieRing CENegativeCartan.envelopingLieModule
  CENegativeCartan.nilradicalLieRing CENegativeCartan.nilradicalLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U₋" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "Uᵇ" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "T" n => (U₋ ⊗[K] (⋀[K]^n (nNeg H Δ)))
local notation "θ" => Chevalley.nilradicalEquiv H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

/-- The Cartan acts by the specified weight minus its action in the negative CE chart. -/
def cartanOperator (μ : H →ₗ[K] K) (n : ℕ) : H →ₗ[K] Module.End K (T n) :=
  ((Algebra.lsmul K K (A := K) (T n)).toLinearMap.comp μ) -
    (LieModule.toEnd K H (T n)).toLinearMap

theorem cartanOperator_apply (μ : H →ₗ[K] K) (n : ℕ) (h : H) (z : T n) :
    cartanOperator H Δ μ n h z = μ h • z - CENegativeCartan.operator H Δ n h z := by
  rw [CENegativeCartan.operator_eq_lie]
  rfl

/-- Use the positive generators through the signed transpose and the existing left action. -/
def nilradicalHom (n : ℕ) : nPos H Δ →ₗ⁅K⁆ Module.End K (T n) :=
  (restrictEnveloping (k := K) (g := nNeg H Δ) (M := T n)).comp (θ).toLieHom

theorem nilradicalHom_apply (n : ℕ) (x : nPos H Δ) (z : T n) :
    nilradicalHom H Δ n x z = UniversalEnvelopingAlgebra.ι K ((θ) x) • z := rfl

/-- The shifted Cartan operators commute. -/
theorem cartan_lie_cartan (μ : H →ₗ[K] K) (n : ℕ) (h k : H) :
    ⁅cartanOperator H Δ μ n h,cartanOperator H Δ μ n k⁆ = 0 := by
  letI := (generatorBasis H Δ).isLieAbelian_cartan
  apply LinearMap.ext
  intro z
  have hc : CENegativeCartan.operator H Δ n h (CENegativeCartan.operator H Δ n k z) =
      CENegativeCartan.operator H Δ n k (CENegativeCartan.operator H Δ n h z) := by
    simp only [CENegativeCartan.operator_eq_lie,LieModule.toEnd_apply_apply]
    rw [leibniz_lie,trivial_lie_zero H H,zero_lie,zero_add]
  rw [Ring.lie_def]
  change cartanOperator H Δ μ n h (cartanOperator H Δ μ n k z) -
    cartanOperator H Δ μ n k (cartanOperator H Δ μ n h z) = 0
  simp only [cartanOperator_apply,smul_sub,map_sub,map_smul,smul_smul]
  rw [hc,mul_comm (μ h) (μ k)]
  abel

/-- The Cartan and positive generator actions have the actual Borel cross bracket. -/
theorem cartan_lie_nilradical (μ : H →ₗ[K] K) (n : ℕ) (h : H) (x : nPos H Δ) :
    ⁅cartanOperator H Δ μ n h,nilradicalHom H Δ n x⁆ =
      nilradicalHom H Δ n (RelativeBorel.nilradicalOperator H Δ h x) := by
  apply LinearMap.ext
  intro z
  let a := UniversalEnvelopingAlgebra.ι K ((θ) x)
  rw [Ring.lie_def]
  change cartanOperator H Δ μ n h (nilradicalHom H Δ n x z) -
    nilradicalHom H Δ n x (cartanOperator H Δ μ n h z) = _
  rw [cartanOperator_apply,cartanOperator_apply,nilradicalHom_apply,nilradicalHom_apply,
    nilradicalHom_apply,signed_operator,map_neg,neg_smul]
  change μ h • (a • z) - CENegativeCartan.operator H Δ n h (a • z) -
    a • (μ h • z - CENegativeCartan.operator H Δ n h z) =
    -(UniversalEnvelopingAlgebra.ι K (CENegativeCartan.nilradicalOperator H Δ h ((θ) x)) • z)
  rw [CENegativeCartan.operator_smul,CENegativeCartan.enveloping_operator_iota,
    smul_sub,smul_comm a (μ h)]
  abel

/-- Combine the two linear operators using the actual Borel decomposition. -/
def borelOperator (μ : H →ₗ[K] K) (n : ℕ) : bPos H Δ →ₗ[K] Module.End K (T n) :=
  ((cartanOperator H Δ μ n).coprod (nilradicalHom H Δ n).toLinearMap).comp
    (decomposition H Δ).symm.toLinearMap

theorem borelOperator_cartan (μ : H →ₗ[K] K) (n : ℕ) (h : H) :
    borelOperator H Δ μ n (BorelFlag.cartanInclusion H Δ h) = cartanOperator H Δ μ n h := by
  have he : decomposition H Δ (h,0) = BorelFlag.cartanInclusion H Δ h := by
    rw [decomposition_apply,map_zero,add_zero]
  rw [← he]
  change ((cartanOperator H Δ μ n).coprod (nilradicalHom H Δ n).toLinearMap)
    ((decomposition H Δ).symm (decomposition H Δ (h,0))) = _
  rw [LinearEquiv.symm_apply_apply]
  change cartanOperator H Δ μ n h + nilradicalHom H Δ n 0 = _
  rw [map_zero,add_zero]

theorem borelOperator_nilradical (μ : H →ₗ[K] K) (n : ℕ) (x : nPos H Δ) :
    borelOperator H Δ μ n (BorelFlag.positiveInclusion H Δ x) = nilradicalHom H Δ n x := by
  have he : decomposition H Δ (0,x) = BorelFlag.positiveInclusion H Δ x := by
    rw [decomposition_apply,map_zero,zero_add]
  rw [← he]
  change ((cartanOperator H Δ μ n).coprod (nilradicalHom H Δ n).toLinearMap)
    ((decomposition H Δ).symm (decomposition H Δ (0,x))) = _
  rw [LinearEquiv.symm_apply_apply]
  change cartanOperator H Δ μ n 0 + nilradicalHom H Δ n x = _
  rw [map_zero,zero_add]

/-- These operators form a genuine Lie representation of the upper Borel. -/
def representation (μ : H →ₗ[K] K) (n : ℕ) : bPos H Δ →ₗ⁅K⁆ Module.End K (T n) where
  toLinearMap := borelOperator H Δ μ n
  map_lie' := by
    intro p q
    obtain ⟨⟨h,x⟩,rfl⟩ := (decomposition H Δ).surjective p
    obtain ⟨⟨k,y⟩,rfl⟩ := (decomposition H Δ).surjective q
    letI := (generatorBasis H Δ).isLieAbelian_cartan
    have hhk : ⁅BorelFlag.cartanInclusion H Δ h,BorelFlag.cartanInclusion H Δ k⁆ = 0 := by
      rw [← LieHom.map_lie,trivial_lie_zero H H,map_zero]
    have hxk : ⁅BorelFlag.positiveInclusion H Δ x,BorelFlag.cartanInclusion H Δ k⁆ =
      -BorelFlag.positiveInclusion H Δ (RelativeBorel.nilradicalOperator H Δ k x) := by
      rw [← lie_skew,cartan_positive_lie]
    have hxy : ⁅BorelFlag.positiveInclusion H Δ x,BorelFlag.positiveInclusion H Δ y⁆ =
      BorelFlag.positiveInclusion H Δ ⁅x,y⁆ := (BorelFlag.positiveInclusion H Δ).map_lie x y |>.symm
    change borelOperator H Δ μ n ⁅decomposition H Δ (h,x),decomposition H Δ (k,y)⁆ =
      ⁅borelOperator H Δ μ n (decomposition H Δ (h,x)),
        borelOperator H Δ μ n (decomposition H Δ (k,y))⁆
    simp only [decomposition_apply,add_lie,lie_add,hhk,hxk,hxy,cartan_positive_lie,
      map_add,map_neg,map_zero,borelOperator_cartan,borelOperator_nilradical,cartan_lie_cartan]
    rw [← lie_skew (nilradicalHom H Δ n x) (cartanOperator H Δ μ n k),
      cartan_lie_nilradical,cartan_lie_nilradical,← (nilradicalHom H Δ n).map_lie]

/-- The ordinary CE boundary commutes with the actual Borel representation. -/
theorem boundary_operator (μ : H →ₗ[K] K) (n : ℕ) (b : bPos H Δ) (z : T (n+1)) :
    freeComplexD n (representation H Δ μ (n+1) b z) =
      representation H Δ μ n b (freeComplexD n z) := by
  obtain ⟨⟨h,x⟩,rfl⟩ := (decomposition H Δ).surjective b
  change freeComplexD n (borelOperator H Δ μ (n+1) (decomposition H Δ (h,x)) z) =
    borelOperator H Δ μ n (decomposition H Δ (h,x)) (freeComplexD n z)
  simp only [decomposition_apply,map_add,LinearMap.add_apply,borelOperator_cartan,
    borelOperator_nilradical,cartanOperator_apply,nilradicalHom_apply,map_sub,map_smul,
    CENegativeCartan.boundary_operator]
  congr 1
  repeat rw [← freeBoundaryU_restrictScalars]
  exact (freeBoundaryU n).map_smul _ _

/-- The actual enveloping-module structure arising from this Borel representation. -/
def termModule (μ : H →ₗ[K] K) (n : ℕ) : Module Uᵇ (T n) :=
  envelopingModule (representation H Δ μ n)

end BGG.RelativeBorelFreeCE