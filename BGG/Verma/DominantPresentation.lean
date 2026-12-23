import BGG.Verma.DominantMaximal
import BGG.Verma.ShapovalovElementPolynomial

/-! The annihilator presentation of a finite-dimensional simple module (§2.6). -/

noncomputable section
namespace BGG.Verma.DominantPresentation
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The binomial commutator identity, including the zero exponent. -/
theorem pow_commutator (F : Type*) [Field F] {A : Type*} [Ring A] [Algebra F A]
    (x y : A) (n : ℕ) :
    x^n*y - y*x^n = ∑ j ∈ (Finset.range (n+1)).erase 0, (n.choose j : F) •
      ((LieAlgebra.ad F A x ^ j) y * x^(n-j)) := by
  rw [pow_mul_inner_ad_range (K := F),sub_eq_iff_eq_add]
  have h₀ : 0 ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.succ_pos n)
  rw [← Finset.sum_erase_add _ _ h₀]
  simp

universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "I" => relationIdeal (highestWeightRelations H (nPos H Δ) lam)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

/-- Add the powers of the simple lowering operators to the Verma relations. -/
def definingIdeal (h : DominantIntegral H Δ lam) : Submodule U U :=
  I ⊔ ⨆ i : Δ.support, Submodule.span U
    {(UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).f i) ^ ((h i).choose + 1))}

/-- The image of the extra relations in the Verma module is its maximal submodule. -/
theorem powers_map_eq_maximal (h : DominantIntegral H Δ lam) :
    (⨆ i : Δ.support, Submodule.span U
      {(UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).f i) ^ ((h i).choose + 1))}).map
      (I).mkQ = maximalSubmodule H Δ lam := by
  rw [Submodule.map_iSup,DominantMaximal.maximalSubmodule_eq_lowering_spans H Δ lam h]
  apply iSup_congr
  intro i
  rw [Submodule.map_span,Set.image_singleton]
  have he (a : U) : (I).mkQ a = a • generator H Δ lam := by
    change Submodule.Quotient.mk a = a • (Submodule.Quotient.mk (1 : U) : U ⧸ (I))
    rw [← Submodule.Quotient.mk_smul,smul_eq_mul,mul_one]
  rw [he]

/-- The natural projection from the enveloping algebra to the simple module. -/
def projection : U →ₗ[U] SimpleQuotient H Δ lam :=
  (maximalSubmodule H Δ lam).mkQ.comp (I).mkQ

theorem projection_apply (a : U) :
    projection H Δ lam a = a • simpleGenerator H Δ lam := by
  change projection H Δ lam a = a • projection H Δ lam 1
  rw [← map_smul,smul_eq_mul,mul_one]

theorem projection_surjective : Function.Surjective (projection H Δ lam) :=
  (maximalSubmodule H Δ lam).mkQ_surjective.comp (I).mkQ_surjective

/-- The annihilator of the highest vector consists exactly of the stated relations. -/
theorem projection_ker (h : DominantIntegral H Δ lam) :
    (projection H Δ lam).ker = definingIdeal H Δ lam h := by
  change LinearMap.ker ((maximalSubmodule H Δ lam).mkQ.comp (I).mkQ) = _
  rw [LinearMap.ker_comp,Submodule.ker_mkQ,← powers_map_eq_maximal H Δ lam h,
    Submodule.comap_map_mkQ]
  rfl

/-- The resulting quotient presentation of the simple module. -/
def quotientEquiv (h : DominantIntegral H Δ lam) :
    (U ⧸ definingIdeal H Δ lam h) ≃ₗ[U] SimpleQuotient H Δ lam :=
  (Submodule.quotEquivOfEq _ _ (projection_ker H Δ lam h).symm).trans
    ((projection H Δ lam).quotKerEquivOfSurjective (projection_surjective H Δ lam))

end BGG.Verma.DominantPresentation
