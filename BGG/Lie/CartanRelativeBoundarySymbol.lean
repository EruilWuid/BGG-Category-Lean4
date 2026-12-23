import BGG.Lie.CartanRelativePolynomialChains

/-! The Cartan-relative boundary has the ordinary quotient-space Koszul symbol. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW BGG.PolynomialKoszul
open RelativeWeightProjective
open scoped ModuleCat.Algebra TensorProduct DirectSum Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Q[" n "]" => (⋀[K]^n (Space H))
local notation "m" => finrank K (nNeg H Δ) + finrank K (nPos H Δ)
local notation "A" => MvPolynomial (Fin m) K
local notation "E[" n "]" => (A ⊗[K] Q[n])
local notation "F[" n "," d "]" => degreeLevel K (Space H) m n d
local notation "σ[" n "," d "]" => coefficientComponent K (Space H) m n d
local notation "B" => cartanLastBasis H Δ
local notation "ι" => UniversalEnvelopingAlgebra.ι K

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

/-- The actual boundary conjugated by its polynomial coefficient charts. -/
def polynomialBoundary (n : ℕ) : E[n+1] →ₗ[K] E[n] :=
  (polynomialChainCoordinates H Δ n).toLinearMap.comp
    (((projectiveBoundary H Δ n).hom.hom.restrictScalars K).comp
      (polynomialChainCoordinates H Δ (n+1)).symm.toLinearMap)

/-- In polynomial coordinates an actual wedge boundary has the same root action and bracket terms. -/
theorem polynomialBoundary_tmul_wedge (n : ℕ) (p : A) (v : Fin (n+1) → Space H) :
    let u := rootMultiplication H Δ ((rootPolynomialCoordinates H Δ).symm p)
    polynomialBoundary H Δ n (p ⊗ₜ[K] exteriorPower.ιMulti K (n+1) v) =
      (∑ i : Fin (n+1), (-1:ℤ)^(i:ℕ) • polynomialChainCoordinates H Δ n
        ((u * ι (rootSection H Δ (v i))) • universalCochain H Δ n
          (exteriorPower.ιMulti K n (i.removeNth v)))) +
      polynomialChainCoordinates H Δ n (u • universalCochain H Δ n (exteriorProjection H n
        (CEAugmentation.freeComplexBracket n (exteriorPower.ιMulti K (n+1) (rootSection H Δ ∘ v))))) := by
  let u := rootMultiplication H Δ ((rootPolynomialCoordinates H Δ).symm p)
  change polynomialChainCoordinates H Δ n ((projectiveBoundary H Δ n).hom.hom
    ((polynomialChainCoordinates H Δ (n+1)).symm (p ⊗ₜ[K] exteriorPower.ιMulti K (n+1) v))) = _
  rw [polynomialChainCoordinates_symm_tmul,LinearMap.map_smul,projectiveBoundary_universal_wedge,
    smul_add,Finset.smul_sum,map_add,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change polynomialChainCoordinates H Δ n (u • ((-1:ℤ)^(i:ℕ) • _)) = _
  rw [smul_comm u,smul_smul,map_zsmul]

private theorem polynomialBoundary_wedge_filtered (n d : ℕ) (p : A) (hp : p.totalDegree ≤ d)
    (v : Fin (n+1) → Space H) :
    polynomialBoundary H Δ n (p ⊗ₜ[K] exteriorPower.ιMulti K (n+1) v) ∈ F[n,d+1] := by
  let t := (rootPolynomialCoordinates H Δ).symm p
  have ht : (rootPolynomialCoordinates H Δ t).totalDegree ≤ d := by simpa [t] using hp
  have hu := rootMultiplication_filtered H Δ t d ht
  rw [polynomialBoundary_tmul_wedge]
  apply Submodule.add_mem
  · apply Submodule.sum_mem
    intro i _
    apply (F[n,d+1]).toAddSubgroup.zsmul_mem
    exact polynomialChainCoordinates_action_filtered H Δ n (d+1) _
      (mul_mem_wordFiltration B hu (iota_mem_wordFiltration B (rootSection H Δ (v i)))) _
  · exact degreeLevel_mono n (Nat.le_succ d) (polynomialChainCoordinates_action_filtered H Δ n d _ hu _)

/-- The actual relative boundary raises polynomial coefficient degree by at most one. -/
theorem polynomialBoundary_filtered (n d : ℕ) {z : E[n+1]} (hz : z ∈ F[n+1,d]) :
    polynomialBoundary H Δ n z ∈ F[n,d+1] := by
  suffices F[n+1,d] ≤ (F[n,d+1]).comap (polynomialBoundary H Δ n) from this hz
  apply Submodule.span_le.mpr
  rintro _ ⟨p,hp,w,rfl⟩
  let f := (polynomialBoundary H Δ n).comp (TensorProduct.mk K A Q[n+1] p)
  have h : (F[n,d+1]).mkQ.comp f = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact polynomialBoundary_wedge_filtered H Δ n d p hp v
  exact (Submodule.Quotient.mk_eq_zero (F[n,d+1])).mp (LinearMap.congr_fun h w)

private theorem polynomialBoundary_wedge_symbol (n d : ℕ) (p : A) (hp : p.totalDegree ≤ d)
    (v : Fin (n+1) → Space H) :
    σ[n,d+1] (polynomialBoundary H Δ n (p ⊗ₜ[K] exteriorPower.ιMulti K (n+1) v)) =
      differential (rootPBWBasis H Δ) n (σ[n+1,d] (p ⊗ₜ[K] exteriorPower.ιMulti K (n+1) v)) := by
  let t := (rootPolynomialCoordinates H Δ).symm p
  have ht : (rootPolynomialCoordinates H Δ t).totalDegree ≤ d := by simpa [t] using hp
  have hu := rootMultiplication_filtered H Δ t d ht
  rw [polynomialBoundary_tmul_wedge,map_add,map_sum]
  rw [coefficientComponent_eq_zero_of_degreeLevel n d (d+1)
    (polynomialChainCoordinates_action_filtered H Δ n d _ hu _) (Nat.lt_succ_self d),add_zero]
  change _ = differential (rootPBWBasis H Δ) n
    (MvPolynomial.homogeneousComponent d p ⊗ₜ[K] exteriorPower.ιMulti K (n+1) v)
  rw [differential_tmul_wedge]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  have h := mul_mem_wordFiltration B hu (iota_mem_wordFiltration B (rootSection H Δ (v i)))
  rw [polynomialChainCoordinates_action_symbol H Δ n (d+1) _ h,
    ← rootPolynomialProjection_homogeneous H Δ (0 : H →ₗ[K] K) (d+1) _ h,
    rootPolynomialProjection_mul_section H Δ 0 t d ht,LinearEquiv.apply_symm_apply]

/-- For every filtration-bounded chain the leading relative boundary is the polynomial Koszul boundary. -/
theorem polynomialBoundary_symbol (n d : ℕ) (z : E[n+1]) (hz : z ∈ F[n+1,d]) :
    σ[n,d+1] (polynomialBoundary H Δ n z) = differential (rootPBWBasis H Δ) n (σ[n+1,d] z) := by
  let f := (σ[n,d+1]).comp (polynomialBoundary H Δ n)
  let g := ((differential (rootPBWBasis H Δ) n).restrictScalars K).comp (σ[n+1,d])
  have h : F[n+1,d] ≤ (f-g).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,w,rfl⟩
    let insert := TensorProduct.mk K A Q[n+1] p
    have hw : f.comp insert = g.comp insert := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      exact polynomialBoundary_wedge_symbol H Δ n d p hp
    exact sub_eq_zero.mpr (LinearMap.congr_fun hw w)
  exact sub_eq_zero.mp (h hz)

end BGG.Lie.CartanQuotient
