import BGG.Lie.CartanRelativeBoundarySymbol
import BGG.Lie.CartanRelativeAugmentation
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-! Exactness and the genuine projective resolution of the trivial Cartan-weight module. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PolynomialKoszul
open RelativeWeightProjective
open scoped ModuleCat.Algebra TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "W" => AmbientWeightCategory H
local notation "C[" q "]" => projectiveTerm H Δ q
local notation "m" => finrank K (nNeg H Δ) + finrank K (nPos H Δ)
local notation "E[" q "]" => (MvPolynomial (Fin m) K ⊗[K] (⋀[K]^q (Space H)))
local notation "D[" q "]" => polynomialBoundary H Δ q
local notation "F[" q "," d "]" => degreeLevel K (Space H) m q d
local notation "σ[" q "," d "]" => coefficientComponent K (Space H) m q d

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

theorem polynomialBoundary_squared (n : ℕ) (z : E[n+2]) : D[n] (D[n+1] z) = 0 := by
  let x := (polynomialChainCoordinates H Δ (n+2)).symm z
  have h := congrArg (fun f : C[n+2] ⟶ C[n] => f.hom.hom x) (projectiveBoundary_squared H Δ n)
  change (projectiveBoundary H Δ n).hom.hom ((projectiveBoundary H Δ (n+1)).hom.hom x) = 0 at h
  simp only [polynomialBoundary,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.restrictScalars_apply,
    LinearEquiv.symm_apply_apply]
  rw [show (projectiveBoundary H Δ n).hom.hom ((projectiveBoundary H Δ (n+1)).hom.hom
    ((polynomialChainCoordinates H Δ (n+2)).symm z)) = 0 from h,map_zero]

/-- Repeatedly removing a lift of the leading symbol expresses a positive relative cycle as a boundary. -/
theorem polynomialBoundary_of_cycle (n d : ℕ) (z : E[n+1]) (hf : z ∈ F[n+1,d]) (hz : D[n] z = 0) :
    ∃ y, D[n+1] y = z := by
  let b := rootPBWBasis H Δ
  induction d generalizing z with
  | zero =>
    have hs : differential b n (σ[n+1,0] z) = 0 := by
      rw [← polynomialBoundary_symbol H Δ n 0 z hf,hz,map_zero]
    have hzero := constant_cycle_zero b _ hs (coefficientComponent_idem b 0 z)
    have h := eq_zero_of_degreeLevel_zero_of_component_zero (n+1) hf hzero
    exact ⟨0,(map_zero _).trans h.symm⟩
  | succ d ih =>
    have hs : differential b n (σ[n+1,d+1] z) = 0 := by
      rw [← polynomialBoundary_symbol H Δ n (d+1) z hf,hz,map_zero]
    obtain ⟨y,hy,hdy⟩ := homogeneous_primitive b d _ hs (coefficientComponent_idem b (d+1) z)
    have hyf : y ∈ F[n+2,d] := hy ▸ coefficientComponent_mem_degreeLevel (n+2) d y
    let r := z - D[n+1] y
    have hrf : r ∈ F[n+1,d+1] := Submodule.sub_mem _ hf (polynomialBoundary_filtered H Δ (n+1) d hyf)
    have hrs : σ[n+1,d+1] r = 0 := by
      change σ[n+1,d+1] (z - D[n+1] y) = 0
      rw [map_sub,polynomialBoundary_symbol H Δ (n+1) d y hyf,hy,hdy,sub_self]
    have hrz : D[n] r = 0 := by
      change D[n] (z - D[n+1] y) = 0
      rw [map_sub,hz,polynomialBoundary_squared H Δ n y,sub_zero]
    obtain ⟨x,hx⟩ := ih r (degreeLevel_lower_of_component_zero (n+1) d hrf hrs) hrz
    exact ⟨x+y,by rw [map_add,hx,show r = z - D[n+1] y from rfl,sub_add_cancel]⟩

/-- Exactness of the underlying actual relative boundary maps at all positive degrees. -/
theorem projectiveBoundary_function_exact (n : ℕ) :
    Function.Exact (projectiveBoundary H Δ (n+1)).hom.hom (projectiveBoundary H Δ n).hom.hom := by
  intro x
  let e := polynomialChainCoordinates H Δ (n+1)
  let z := e x
  constructor
  · intro hx
    have hz : D[n] z = 0 := by
      change polynomialChainCoordinates H Δ n
        ((projectiveBoundary H Δ n).hom.hom (e.symm (e x))) = 0
      rw [LinearEquiv.symm_apply_apply,hx,map_zero]
    obtain ⟨d,hd⟩ := exists_mem_degreeLevel (n+1) z
    obtain ⟨y,hy⟩ := polynomialBoundary_of_cycle H Δ n d z hd hz
    exact ⟨(polynomialChainCoordinates H Δ (n+2)).symm y,e.injective hy⟩
  · rintro ⟨y,rfl⟩
    exact congrArg (fun f : C[n+2] ⟶ C[n] => f.hom.hom y) (projectiveBoundary_squared H Δ n)

/-- The actual projective complex is exact in positive degrees in the ambient category. -/
theorem projectiveBoundary_exact (n : ℕ) :
    (ShortComplex.mk (projectiveBoundary H Δ (n+1)) (projectiveBoundary H Δ n)
      (projectiveBoundary_squared H Δ n)).Exact := by
  let S := ShortComplex.mk (projectiveBoundary H Δ (n+1)) (projectiveBoundary H Δ n)
    (projectiveBoundary_squared H Δ n)
  apply (S.exact_map_iff_of_faithful (RelativeWeightModules.inclusion K L H)).mp
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    (projectiveBoundary_function_exact H Δ n)

/-- The augmentation is a quasi-isomorphism to the trivial module in degree zero. -/
theorem augmentation_quasiIso : QuasiIso (augmentationChainMap H Δ) where
  quasiIsoAt i := by
    cases i with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      constructor
      · change (ShortComplex.mk ((projectiveComplex H Δ).d 1 0) ((augmentationChainMap H Δ).f 0) _).Exact
        simpa [projectiveComplex_d,augmentationChainMap_f_zero] using projectiveAugmentation_exact H Δ
      · change Epi ((augmentationChainMap H Δ).f 0)
        rw [augmentationChainMap_f_zero]
        exact Cofork.IsColimit.epi (augmentation_isCokernel H Δ)
    | succ i =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ (i+2) (i+1) i (by simp) (by simp)]
      simpa [HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',projectiveComplex_d]
        using projectiveBoundary_exact H Δ i

/-- The relative Chevalley–Eilenberg projectives form a resolution of the trivial object. -/
def projectiveResolution : ProjectiveResolution (trivialObject H) where
  complex := projectiveComplex H Δ
  projective n := projectiveTerm_projective H Δ n
  π := augmentationChainMap H Δ
  quasiIso := augmentation_quasiIso H Δ

end BGG.Lie.CartanQuotient
