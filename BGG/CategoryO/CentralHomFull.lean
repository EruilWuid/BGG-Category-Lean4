import BGG.CategoryO.CentralGenerator
import BGG.CategoryO.CentralAlgebra
import Mathlib.CategoryTheory.Generator.Preadditive
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! Fullness of the actual Hom representation for a finite projective generator. -/
noncomputable section
namespace BGG.CategoryO
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open ZeroObject
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
set_option allowUnsafeReducibility true
attribute [local reducible] centralHomFunctor finiteCopies

/-- Extend an End(P)-linear map to a map on finitely many copies of P. -/
def liftHomOnCopies (P X Y : CentralCategory H Δ χ)
    (h : (P ⟶ X) →ₗ[(End P)ᵐᵒᵖ] (P ⟶ Y)) :
    (n : ℕ) → (finiteCopies H Δ χ P n ⟶ X) → (finiteCopies H Δ χ P n ⟶ Y)
  | 0, _ => 0
  | n+1, q => biprod.desc
      (liftHomOnCopies P X Y h n (biprod.inl ≫ q)) (h (biprod.inr ≫ q))

attribute [local reducible] liftHomOnCopies

theorem liftHomOnCopies_spec (P X Y : CentralCategory H Δ χ)
    (h : (P ⟶ X) →ₗ[(End P)ᵐᵒᵖ] (P ⟶ Y))
    (n : ℕ) (q : finiteCopies H Δ χ P n ⟶ X) (t : P ⟶ finiteCopies H Δ χ P n) :
    t ≫ liftHomOnCopies H Δ χ P X Y h n q = h (t ≫ q) := by
  have hlinear (a : End P) (b : P ⟶ X) : h (a ≫ b) = a ≫ h b :=
    h.map_smul (MulOpposite.op a) b
  induction n with
  | zero =>
    have ht : t = 0 := (isZero_zero (CentralCategory H Δ χ)).eq_of_tgt t 0
    rw [ht]
    simp [liftHomOnCopies]
  | succ n ih =>
    obtain ⟨t₁,t₂,ht⟩ := biprod.decomp_hom_to t
    rw [ht]
    simp only [Preadditive.add_comp, Category.assoc, liftHomOnCopies,
      biprod.inl_desc, biprod.inr_desc, map_add]
    rw [ih, hlinear]

/-- Finite presentations by a projective separator make the actual Hom functor full. -/
theorem centralHomFunctor_full_of_finiteCopies (P : CentralCategory H Δ χ) [Projective P]
    (hsep : IsSeparator P)
    (hfinite : ∀ X : CentralCategory H Δ χ, ∃ n : ℕ,
      ∃ q : finiteCopies H Δ χ P n ⟶ X, Function.Surjective q.hom) :
    (centralHomFunctor H Δ χ P).Full := by
  constructor
  intro X Y h
  let hh : (P ⟶ X) →ₗ[(End P)ᵐᵒᵖ] (P ⟶ Y) := h.hom
  obtain ⟨n,q,hq⟩ := hfinite X
  letI : Epi q := (centralCategory_epi_iff_surjective H Δ χ q).mpr hq
  let a := liftHomOnCopies H Δ χ P X Y hh n q
  have hk : kernel.ι q ≫ a = 0 := by
    apply (Preadditive.isSeparator_iff P).mp hsep
    intro t
    rw [← Category.assoc]
    change (t ≫ kernel.ι q) ≫ liftHomOnCopies H Δ χ P X Y hh n q = 0
    rw [liftHomOnCopies_spec, Category.assoc, kernel.condition, comp_zero, map_zero]
  let b := Abelian.epiDesc q a hk
  refine ⟨b, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  obtain ⟨s,hs⟩ := Projective.factors t q
  change t ≫ b = h.hom t
  rw [← hs, Category.assoc, Abelian.comp_epiDesc]
  exact liftHomOnCopies_spec H Δ χ P X Y hh n q s

/-- A separator also makes the same actual module-valued functor faithful. -/
theorem centralHomFunctor_faithful_of_separator (P : CentralCategory H Δ χ)
    (hsep : IsSeparator P) : (centralHomFunctor H Δ χ P).Faithful :=
  (isSeparator_iff_faithful_preadditiveCoyonedaObj P).mp hsep

/-- Fullness is instantiated at the finite Weyl-orbit generator constructed in O. -/
theorem centralGeneratorHom_full (μ : H →ₗ[K] K) :
    (centralHomFunctor H Δ (Center.centralCharacter H Δ μ) (centralGenerator H Δ μ)).Full :=
  centralHomFunctor_full_of_finiteCopies H Δ (Center.centralCharacter H Δ μ)
    (centralGenerator H Δ μ) (centralGenerator_isSeparator H Δ μ)
    (centralGenerator_finiteCopies_surjects H Δ μ)

/-- Faithfulness is also proved for the same actual generator. -/
theorem centralGeneratorHom_faithful (μ : H →ₗ[K] K) :
    (centralHomFunctor H Δ (Center.centralCharacter H Δ μ) (centralGenerator H Δ μ)).Faithful :=
  centralHomFunctor_faithful_of_separator H Δ (Center.centralCharacter H Δ μ)
    (centralGenerator H Δ μ) (centralGenerator_isSeparator H Δ μ)

end BGG.CategoryO
