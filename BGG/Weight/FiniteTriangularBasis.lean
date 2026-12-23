import BGG.Weight.TriangularFamily
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.WellFoundedSet

/-! Integral triangular bases detected by finitely many weight coefficients. -/
noncomputable section
namespace BGG.TriangularBasis

open Module
open scoped Classical

variable {I M : Type*} [PartialOrder I] [AddCommGroup M] [Module ℤ M]

/-- Independence can be checked after any linear map to coordinate functions. -/
theorem independent (F : M →ₗ[ℤ] (I → ℤ)) (v : I → M)
    (hd : ∀ i, F (v i) i = 1) (hs : ∀ i j, ¬ j ≤ i → F (v i) j = 0) :
    LinearIndependent ℤ v :=
  LinearIndependent.of_comp F (linearIndependent_of_unitriangular (F ∘ v) hd hs)

/-- A finite unitriangular family spans every coordinate function, over the
integers and with no total order on the index set. -/
theorem span [Finite I] (f : I → I → ℤ)
    (hd : ∀ i, f i i = 1) (hs : ∀ i j, ¬ j ≤ i → f i j = 0) :
    Submodule.span ℤ (Set.range f) = ⊤ := by
  let := Fintype.ofFinite I
  let b := Pi.basisFun ℤ I
  let S := Submodule.span ℤ (Set.range f)
  have hb (i : I) : b i ∈ S := by
    apply (Set.finite_univ : (Set.univ : Set I).Finite).isWF.induction (Set.mem_univ i)
    intro j _ ih
    have hj := b.sum_repr (f j)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      show b.repr (f j) j = 1 by simpa only [b,Pi.basisFun_repr] using hd j, one_smul] at hj
    have hrest : (∑ k ∈ Finset.univ.erase j, b.repr (f j) k • b k) ∈ S := by
      apply Submodule.sum_mem
      intro k hk
      by_cases h : k ≤ j
      · exact S.smul_mem _ (ih k (Set.mem_univ k)
          (lt_of_le_of_ne h (Finset.mem_erase.mp hk).1))
      · rw [show b.repr (f j) k = 0 by simpa only [b,Pi.basisFun_repr] using hs j k h,zero_smul]
        exact S.zero_mem
    have hmem : f j ∈ S := Submodule.subset_span (Set.mem_range_self j)
    rw [← hj] at hmem
    exact (Submodule.add_mem_iff_right S hrest).mp hmem
  apply top_unique
  rw [← b.span_eq]
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hb i)

/-- A triangular generating family makes its coefficient map an isomorphism. -/
def coordinates [Finite I] (F : M →ₗ[ℤ] (I → ℤ)) (v : I → M)
    (hv : Submodule.span ℤ (Set.range v) = ⊤)
    (hd : ∀ i, F (v i) i = 1) (hs : ∀ i j, ¬ j ≤ i → F (v i) j = 0) :
    M ≃ₗ[ℤ] (I → ℤ) :=
  LinearEquiv.ofBijective F
    (LinearMap.bijective_of_linearIndependent_of_span_eq_top hv
      (linearIndependent_of_unitriangular (F ∘ v) hd hs) (span (F ∘ v) hd hs))

/-- Once one coefficient map is injective, any unitriangular family in these
coordinates is an integral basis. -/
def basis [Finite I] (F : M →ₗ[ℤ] (I → ℤ)) (hF : Function.Injective F) (v : I → M)
    (hd : ∀ i, F (v i) i = 1) (hs : ∀ i j, ¬ j ≤ i → F (v i) j = 0) : Basis I ℤ M := by
  apply Basis.mk (independent F v hd hs)
  intro x _
  have hm : F x ∈ Submodule.map F (Submodule.span ℤ (Set.range v)) := by
    rw [Submodule.map_span,← Set.range_comp,span (F ∘ v) hd hs]
    trivial
  obtain ⟨y,hy,hxy⟩ := hm
  exact hF hxy ▸ hy

@[simp] theorem basis_apply [Finite I] (F : M →ₗ[ℤ] (I → ℤ)) (hF : Function.Injective F)
    (v : I → M) (hd : ∀ i, F (v i) i = 1) (hs : ∀ i j, ¬ j ≤ i → F (v i) j = 0)
    (i : I) : basis F hF v hd hs i = v i := by
  rw [basis,Basis.mk_apply]

end BGG.TriangularBasis
