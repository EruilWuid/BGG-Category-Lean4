import BGG.CategoryO.Grothendieck
import BGG.CategoryO.ExtEuler
import BGG.CategoryO.VermaFiniteProjectiveDimension
import BGG.CategoryO.StandardFiltrationCriterionExt
import BGG.CategoryO.DualityCharacter

noncomputable section
namespace BGG.VermaEulerCharacter
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
attribute [local instance] VermaHigherExtBounds.linkage_noetherian
  VermaHigherExtBounds.linkage_enoughProjectives VermaHigherExtBounds.linkage_hasExt
open StandardFiltrationCriterion GrothendieckGroup

local notation "U" => UniversalEnvelopingAlgebra K L

/-- A target isomorphism gives equality of Euler sums in every truncation. -/
theorem euler_iso (X : CategoryO.{u,u,u} K L H (nPos H Δ)) {Y Z : CategoryO.{u,u,u} K L H (nPos H Δ)} (e : Y ≅ Z) (d : ℕ) :
    ExtEuler.eulerPrefix K X Y d = ExtEuler.eulerPrefix K X Z d := by
  unfold ExtEuler.eulerPrefix
  apply Finset.sum_congr rfl
  intro n _
  let f := (Ext.mk₀ e.hom).postcompOfLinear K X (add_zero n)
  let g := (Ext.mk₀ e.inv).postcompOfLinear K X (add_zero n)
  have hgf (a : Ext X Y n) : g (f a) = a := by
    change (a.comp (Ext.mk₀ e.hom) (add_zero n)).comp (Ext.mk₀ e.inv) (add_zero n) = a
    simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.hom_inv_id, Ext.comp_mk₀_id]
  have hfg (a : Ext X Z n) : f (g a) = a := by
    change (a.comp (Ext.mk₀ e.inv) (add_zero n)).comp (Ext.mk₀ e.hom) (add_zero n) = a
    simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.comp_mk₀_id]
  rw [(LinearEquiv.ofBijective f ⟨Function.LeftInverse.injective hgf,
    Function.RightInverse.surjective hfg⟩).finrank_eq]

/-- The finite Ext Euler sum from a Verma module descends to the genuine Grothendieck group. -/
theorem exists_euler_functional (μ : H →ₗ[K] K) (d : ℕ)
    (hd : (VermaFiniteProjectiveDimension.upperFiber H Δ μ).ncard < d) :
    ∃! F : GrothendieckGroup H Δ →ₗ[ℤ] ℤ, ∀ M : CharacterObject H Δ,
      F (classOf M) = ExtEuler.eulerPrefix K (NativeVermaExtensions.vermaObj H Δ μ)
        (criterionObj H Δ M.isInO) d := by
  apply existsUnique_lift
  · intro M N e
    exact euler_iso H Δ _ (ObjectProperty.isoMk _ e.toModuleIso) d
  · intro M N P f g hf hg he
    let i : criterionObj H Δ M.isInO ⟶ criterionObj H Δ N.isInO :=
      ObjectProperty.homMk (ModuleCat.ofHom f)
    let p : criterionObj H Δ N.isInO ⟶ criterionObj H Δ P.isInO :=
      ObjectProperty.homMk (ModuleCat.ofHom g)
    let S := ShortComplex.mk i p (by
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      ext x
      exact (he _).2 ⟨x, rfl⟩)
    have hS : S.ShortExact := by
      apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
        (categoryOInclusion K L H (nPos H Δ))
      exact ModuleCat.shortComplex_shortExact _ he hf hg
    let X := NativeVermaExtensions.vermaObj H Δ μ
    letI : Subsingleton (Ext X S.X₁ d) := VermaFiniteProjectiveDimension.ext_above_card H Δ μ _ d hd
    exact ExtEuler.prefix_additive K X hS (ExtFinite.categoryO_ext_finite H Δ X) d

/-- A dual Verma represents the same class as its corresponding Verma module. -/
theorem dualVerma_class (ν : H →ₗ[K] K) :
    classOf (CharacterObject.of (HighestWeightDuality.dualVermaObj H Δ
      (Chevalley.rootAntiInvolution H Δ) (Chevalley.rootAntiInvolution_cartan H Δ) ν).property) =
      classOf (CharacterObject.verma ν : CharacterObject H Δ) := by
  let X := NativeVermaExtensions.vermaObj H Δ ν
  apply (characterEquiv H Δ).injective
  rw [characterEquiv_classOf, characterEquiv_classOf]
  apply Subtype.ext
  refine (CategoryODuality.formalCharacter_obj H Δ (Chevalley.rootAntiInvolution H Δ)
    (Chevalley.rootAntiInvolution_cartan H Δ) X).trans ?_
  exact formalCharacter_eq_of_equiv (M := X.obj) (N := (CharacterObject.verma ν : CharacterObject H Δ).carrier)
    (LinearEquiv.refl U _)

/-- Evaluation of the finite Euler sum on a dual Verma. -/
theorem euler_dualVerma (μ ν : H →ₗ[K] K) (d : ℕ) :
    ExtEuler.eulerPrefix K (NativeVermaExtensions.vermaObj H Δ μ)
      (HighestWeightDuality.dualVermaObj H Δ (Chevalley.rootAntiInvolution H Δ)
        (Chevalley.rootAntiInvolution_cartan H Δ) ν) (d+1) =
      @ite ℤ (μ = ν) (Classical.propDecidable _) 1 0 := by
  classical
  let τ := Chevalley.rootAntiInvolution H Δ
  let hτ := Chevalley.rootAntiInvolution_cartan H Δ
  let X := NativeVermaExtensions.vermaObj H Δ μ
  let Y := HighestWeightDuality.dualVermaObj H Δ τ hτ ν
  change (∑ n ∈ Finset.range (d+1), (-1 : ℤ)^n * (finrank K (Ext X Y n) : ℤ)) = _
  rw [Finset.sum_eq_single 0]
  · rw [pow_zero, one_mul, (Ext.linearEquiv₀ (R := K)).finrank_eq,
      StandardFiltration.native_verma_dualVerma_finrank H Δ τ hτ μ ν]
    split <;> simp_all
  · intro n _ hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    letI : Subsingleton (Ext X Y (j+1)) :=
      StandardFiltration.verma_ext_succ_dualVerma_subsingleton H Δ τ hτ μ ν j
    simp [Module.finrank_zero_of_subsingleton]
  · simp

/-- Humphreys 6.14: the Verma coordinate is the finite alternating Ext dimension. -/
theorem verma_coordinate_eq_euler (μ : H →ₗ[K] K) (M : CharacterObject H Δ) :
    (vermaBasis H Δ).repr (classOf M) μ =
      ExtEuler.eulerPrefix K (NativeVermaExtensions.vermaObj H Δ μ) (criterionObj H Δ M.isInO)
        ((VermaFiniteProjectiveDimension.upperFiber H Δ μ).ncard + 1) := by
  classical
  let d := (VermaFiniteProjectiveDimension.upperFiber H Δ μ).ncard
  obtain ⟨F, hF, _⟩ := exists_euler_functional H Δ μ (d+1) (Nat.lt_succ_self _)
  have hcoord : F = (vermaBasis H Δ).coord μ := by
    apply (vermaBasis H Δ).ext
    intro ν
    let Y := HighestWeightDuality.dualVermaObj H Δ (Chevalley.rootAntiInvolution H Δ)
      (Chevalley.rootAntiInvolution_cartan H Δ) ν
    have hv : F (vermaBasis H Δ ν) = (if μ = ν then 1 else 0 : ℤ) := by
      rw [vermaBasis_apply, ← dualVerma_class H Δ ν, hF]
      exact euler_dualVerma H Δ μ ν d
    rw [hv, Basis.coord_apply, Basis.repr_self_apply]
    rw [show (ν = μ) = (μ = ν) from propext eq_comm]
  simpa only [hcoord, Basis.coord_apply] using hF M
end BGG.VermaEulerCharacter
