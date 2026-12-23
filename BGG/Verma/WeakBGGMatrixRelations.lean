import BGG.Verma.WeakBGGCanonicalBiproduct
import BGG.Verma.VermaResolutionNonzero

noncomputable section
namespace BGG.Verma.WeakBGGMatrixRelations
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open WeakBGGCanonicalBiproduct
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
private theorem abstract_component_square {C : Type*} [Category C] [Preadditive C]
    {I J K : Type*} [Fintype J] (A : I → C) (B : J → C) (D : K → C)
    [HasBiproduct A] [HasBiproduct B] [HasBiproduct D]
    (f : (⨁ A) ⟶ (⨁ B)) (g : (⨁ B) ⟶ (⨁ D)) (h : f ≫ g = 0)
    (i : I) (k : K) :
    ∑ j, (biproduct.ι A i ≫ f ≫ biproduct.π B j) ≫
      (biproduct.ι B j ≫ g ≫ biproduct.π D k) = 0 := by
  let a := biproduct.ι A i ≫ f
  let b := g ≫ biproduct.π D k
  have ht : ∑ j, biproduct.π B j ≫ biproduct.ι B j = 𝟙 (⨁ B) :=
    IsBilimit.total (biproduct.isBilimit B)
  calc
    _ = ∑ j, a ≫ (biproduct.π B j ≫ biproduct.ι B j) ≫ b := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [a, b, Category.assoc]
    _ = a ≫ (∑ j, biproduct.π B j ≫ biproduct.ι B j) ≫ b := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 0 := by
      rw [ht, Category.id_comp]
      simp only [a, b, Category.assoc, reassoc_of% h, zero_comp, comp_zero]
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)

theorem component_square (n : ℕ) (u : Layer H Δ (n+2)) (v : Layer H Δ n) :
    letI := Fintype.ofFinite (Layer H Δ (n+1))
    ∑ j, component H Δ lam hlam u j ≫ component H Δ lam hlam j v = 0 := by
  classical
  letI := Fintype.ofFinite (Layer H Δ (n+1))
  exact abstract_component_square (summand H Δ lam (n := n+2))
    (summand H Δ lam (n := n+1)) (summand H Δ lam (n := n))
    (differential H Δ lam hlam (n+1)) (differential H Δ lam hlam n)
    (squared H Δ lam hlam n) u v
private def underlyingSplit (n : ℕ) :=
  ((categoryOInclusion K L H (nPos H Δ)).mapIso (splitIso H Δ lam hlam n)).toLinearEquiv

private theorem commutes (n : ℕ) :
    (differential H Δ lam hlam n).hom.hom.comp (underlyingSplit H Δ lam hlam (n+1)).toLinearMap =
    (underlyingSplit H Δ lam hlam n).toLinearMap.comp (WeakBGGRegularResolution.differential H Δ lam n) := by
  have h : (splitIso H Δ lam hlam (n+1)).hom ≫ differential H Δ lam hlam n =
      projectedD H Δ lam hlam n ≫ (splitIso H Δ lam hlam n).hom := by simp [differential]
  exact congrArg (fun f => f.hom.hom) h

theorem exact_succ (n : ℕ) : Function.Exact (differential H Δ lam hlam (n+1)).hom.hom
    (differential H Δ lam hlam n).hom.hom :=
  Function.Exact.of_ladder_linearEquiv_of_exact (commutes H Δ lam hlam (n+1))
    (commutes H Δ lam hlam n) (WeakBGGRegularResolution.exact_succ H Δ lam hlam n)

theorem exists_nonzero_component (n : ℕ) (w : Layer H Δ (n+1)) :
    ∃ v : Layer H Δ n, component H Δ lam hlam w v ≠ 0 := by
  classical
  by_contra! hz
  let μ := Center.dotAction H Δ w.val.val lam
  let p := biproduct.π (summand H Δ lam) w
  let i := biproduct.ι (summand H Δ lam) w
  let q : summand H Δ lam w ⟶ NativeVermaExtensions.simpleObj H Δ μ :=
    ObjectProperty.homMk (ModuleCat.ofHom (maximalSubmodule H Δ μ).mkQ)
  have hkill : i ≫ differential H Δ lam hlam n = 0 := by
    apply biproduct.hom_ext _ _
    intro v
    calc
      _ = component H Δ lam hlam w v := Category.assoc _ _ _
      _ = 0 := hz v
      _ = _ := (show (0 : summand H Δ lam w ⟶ term H Δ lam n) ≫ biproduct.π (summand H Δ lam) v = 0 from zero_comp).symm
  have hin : differential H Δ lam hlam (n+1) ≫ p ≫ q = 0 := by
    apply biproduct.hom_ext' _ _
    intro v
    have hne : Center.dotAction H Δ v.val.val lam ≠ μ := by
      intro h
      have hv := Weight.dominant_weylDot_injective H Δ hlam h
      have hh := congrArg (RootWords.length (rootSystem H) Δ) hv
      rw [v.property, w.property] at hh
      omega
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact VermaResolution.range_le_maximal_of_ne H Δ hne
      (component H Δ lam hlam v w).hom.hom ⟨x,rfl⟩
  let z := generator H Δ μ
  have hcycle : (differential H Δ lam hlam n).hom.hom (i.hom.hom z) = 0 :=
    DFunLike.congr_fun (congrArg (fun f => f.hom.hom) hkill) z
  obtain ⟨y,hy⟩ := ((exact_succ H Δ lam hlam n) _).mp hcycle
  have hh := DFunLike.congr_fun (congrArg (fun f => f.hom.hom) hin) y
  change q.hom.hom (p.hom.hom ((differential H Δ lam hlam (n+1)).hom.hom y)) = 0 at hh
  rw [hy] at hh
  have hip : p.hom.hom (i.hom.hom z) = z :=
    DFunLike.congr_fun (congrArg (fun f => f.hom.hom) (biproduct.ι_π_self (summand H Δ lam) w)) z
  rw [hip] at hh
  exact simpleGenerator_ne_zero H Δ μ hh

end BGG.Verma.WeakBGGMatrixRelations
