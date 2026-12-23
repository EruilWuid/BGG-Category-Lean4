import BGG.CategoryO.SameLengthVermaFlags
import Mathlib.CategoryTheory.Preadditive.Biproducts

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace BGG.FinBiproductRecursive
variable {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
def lastBicone {n : ℕ} (f : Fin (n+1) → C) : Bicone f where
  pt := (⨁ fun i : Fin n => f i.castSucc) ⊞ f (Fin.last n)
  π := Fin.lastCases biprod.snd (fun i => biprod.fst ≫ biproduct.π (fun k : Fin n => f k.castSucc) i)
  ι := Fin.lastCases biprod.inr (fun i => biproduct.ι (fun k : Fin n => f k.castSucc) i ≫ biprod.inl)
  ι_π := by
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    · simp
    · simp [Ne.symm (Fin.castSucc_ne_last b)]
    · simp
    · by_cases h : a = b
      · subst b; simp
      · simp [h, biproduct.ι_π_ne _ h]

theorem lastBicone_total {n : ℕ} (f : Fin (n+1) → C) :
    ∑ j, (lastBicone f).π j ≫ (lastBicone f).ι j = 𝟙 _ := by
  let g := fun i : Fin n => f i.castSucc
  rw [Fin.sum_univ_castSucc]
  simp only [lastBicone, Fin.lastCases_castSucc, Fin.lastCases_last, Category.assoc]
  have h : ∑ i : Fin n, (biprod.fst : ((⨁ g) ⊞ f (Fin.last n)) ⟶ ⨁ g) ≫ biproduct.π g i ≫ biproduct.ι g i ≫
      (biprod.inl : (⨁ g) ⟶ (⨁ g) ⊞ f (Fin.last n)) =
      biprod.fst ≫ biprod.inl := by
    simp_rw [← Category.assoc (biproduct.π g _) (biproduct.ι g _)]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total, Category.id_comp]
  change (∑ i : Fin n, (biprod.fst : ((⨁ g) ⊞ f (Fin.last n)) ⟶ ⨁ g) ≫
    biproduct.π g i ≫ biproduct.ι g i ≫ biprod.inl) + (biprod.snd ≫ biprod.inr) = 𝟙 _
  rw [h]; exact biprod.total

def splitLast {n : ℕ} (f : Fin (n+1) → C) :
    (⨁ f) ≅ (⨁ fun i : Fin n => f i.castSucc) ⊞ f (Fin.last n) :=
  (biproduct.uniqueUpToIso f (isBilimitOfTotal (lastBicone f) (lastBicone_total f))).symm

end BGG.FinBiproductRecursive

namespace BGG.SameLengthVermaFlags
open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ZeroObject
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
def factorSumIsoBiproduct (M : CategoryO.{u,u,u} K L H (nPos H Δ))
    (F : VermaFiltration (M := M.obj) H Δ) (j : ℕ) (hj : j ≤ F.length) :
    factorSum H Δ M F j hj ≅
      ⨁ fun i : Fin j => NativeVermaExtensions.vermaObj H Δ (F.label ⟨i.val, by omega⟩) := by
  induction j with
  | zero =>
    apply Iso.symm
    apply IsZero.isoZero
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← biproduct.total]
    simp
  | succ j ih =>
    exact biprod.mapIso (ih (by omega)) (Iso.refl _) ≪≫ (FinBiproductRecursive.splitLast (fun i : Fin (j+1) => NativeVermaExtensions.vermaObj H Δ (F.label ⟨i.val, by omega⟩))).symm

end BGG.SameLengthVermaFlags
