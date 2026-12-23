import BGG.Lie.CEFreeActionHead
import BGG.Lie.CEFreeCartanOperators
import BGG.Lie.GradedCartan

noncomputable section
namespace BGG.CEAugmentation
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [NeZero (2 : K)]
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ι" => (UniversalEnvelopingAlgebra.ι K : L →ₗ⁅K⁆ U)
local notation "W" n => (⋀[K]^n L)
local notation "C" n => (U ⊗[K] W n)

def freeComplexBracket : ∀ n, (W (n+1)) →ₗ[K] W n
  | 0 => 0
  | n+1 => freeAlternatizedBracket n

def freeComplexD (n : ℕ) : (C (n+1)) →ₗ[K] C n :=
  (freeActionBoundary n).restrictScalars K + TensorProduct.map LinearMap.id (freeComplexBracket n)

theorem freeComplexD_tmul (n : ℕ) (u : U) (w : W (n+1)) :
    freeComplexD n (u ⊗ₜ[K] w) = u • freeActionWedge n w + u ⊗ₜ[K] freeComplexBracket n w := by
  simp only [freeComplexD, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

private theorem chain_ext {V : Type*} [AddCommGroup V] [Module K V] (n : ℕ)
    (f g : (C n) →ₗ[K] V)
    (h : ∀ u v, f (u ⊗ₜ[K] exteriorPower.ιMulti K n v) =
      g (u ⊗ₜ[K] exteriorPower.ιMulti K n v)) : f = g := by
  apply TensorProduct.ext'
  intro u z
  have he : f.comp (TensorProduct.mk K U (W n) u) = g.comp (TensorProduct.mk K U (W n) u) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    exact h u
  exact DFunLike.congr_fun he z

theorem freeCartanE_span (n : ℕ) :
    Submodule.span K {z | ∃ x w, freeCartanE (K := K) (L := L) n x w = z} = ⊤ := by
  let S := Submodule.span K {z | ∃ x w, freeCartanE (K := K) (L := L) n x w = z}
  have he : S.mkQ = 0 := by
    apply chain_ext (n+1)
    intro u v
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    apply Submodule.subset_span
    refine ⟨v 0, u ⊗ₜ[K] exteriorPower.ιMulti K n (Fin.tail v), ?_⟩
    rw [freeCartanE_tmul, wedgePrepend_wedge]
    congr 2
    funext i
    exact Fin.cases (by rfl) (fun _ => rfl) i
  apply top_unique
  intro z _
  apply (Submodule.Quotient.mk_eq_zero S).mp
  exact DFunLike.congr_fun he z

private theorem freeCartanE_usmul (n : ℕ) (x : L) (u : U) (z : C n) :
    freeCartanE n x (u • z) = u • freeCartanE n x z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a w => simp [TensorProduct.smul_tmul']
  | add a b ha hb => simp [smul_add, ha, hb]

private theorem complexBracket_insert (n : ℕ) (x : L) (v : Fin (n+1) → L) :
    freeComplexBracket (n+1) (exteriorPower.ιMulti K (n+2) (Matrix.vecCons x v)) =
      -⁅x, exteriorPower.ιMulti K (n+1) v⁆ -
        wedgePrepend n x (freeComplexBracket n (exteriorPower.ιMulti K (n+1) v)) := by
  cases n with
  | zero =>
    simp [freeComplexBracket, freeAlternatizedBracket_wedge, lie_wedge_signed_head,
      Fin.removeNth_zero]
  | succ n => exact freeAlternatizedBracket_vecCons n x v

theorem freeComplex_zero (x : L) (z : C 0) :
    freeComplexD 0 (freeCartanE 0 x z) = freeCartanQ 0 x z := by
  have he : (freeComplexD (K := K) (L := L) 0).comp (freeCartanE 0 x) = freeCartanQ (K := K) 0 x := by
    apply chain_ext 0
    intro u v
    simp [freeComplexD_tmul, freeComplexBracket, freeActionWedge_ιMulti, Fin.removeNth_zero,
      TensorProduct.smul_tmul', BGG.ExteriorPowerAction.lie_degree_zero]
  exact DFunLike.congr_fun he z

theorem freeComplex_cartan (n : ℕ) (x : L) (z : C (n+1)) :
    freeComplexD (n+1) (freeCartanE (n+1) x z) =
      freeCartanQ (n+1) x z - freeCartanE n x (freeComplexD n z) := by
  have he : (freeComplexD (K := K) (L := L) (n+1)).comp (freeCartanE (n+1) x) =
      freeCartanQ (K := K) (n+1) x - (freeCartanE n x).comp (freeComplexD n) := by
    apply chain_ext (n+1)
    intro u v
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, freeCartanE_tmul,
      wedgePrepend_wedge, freeComplexD_tmul, freeCartanQ_tmul, freeActionWedge_insert,
      complexBracket_insert, smul_sub, TensorProduct.smul_tmul', smul_eq_mul,
      TensorProduct.tmul_sub, TensorProduct.tmul_neg, map_add, freeCartanE_usmul]
    simp only [freeCartanE]
    abel
  exact DFunLike.congr_fun he z

theorem freeComplex_squared (n : ℕ) :
    (freeComplexD (K := K) (L := L) n).comp (freeComplexD (n+1)) = 0 :=
  BGG.GradedCartan.boundary_squared freeComplexD freeCartanE freeCartanQ
    freeCartanE_span (fun m x y z => DFunLike.congr_fun (freeCartanQ_reverse_commutator m x y) z)
    (fun m x y z => DFunLike.congr_fun (freeCartanQ_insert m x y) z)
    freeComplex_zero freeComplex_cartan n

end BGG.CEAugmentation
