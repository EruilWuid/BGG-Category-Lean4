import BGG.CategoryO.StandardFiltrationHom
import BGG.CategoryO.StandardFiltrationCriterionExt

/-! A nonzero quotient of a Verma inside its restricted dual is the simple head. -/
noncomputable section
namespace BGG.VermaDualImage
open CategoryTheory CategoryTheory.Limits Module

section LinearCategory
variable {K C : Type*} [Field K] [Category C] [Abelian C] [Linear K C]

private theorem composition_ne_zero {A X B : C} (e : A ⟶ X) (m : X ⟶ B)
    [Epi e] [Mono m] (h : ¬ IsZero X) : e ≫ m ≠ 0 := by
  intro hz
  have hm : m = 0 := (cancel_epi e).mp (by simpa only [comp_zero] using hz)
  apply h
  apply (IsZero.iff_id_eq_zero X).mpr
  exact (cancel_mono m).mp (by rw [Category.id_comp, zero_comp, hm])

/-- In a one-dimensional Hom space all nonzero epi--mono middle objects are isomorphic. -/
theorem middle_iso {A B S X : C} (q : A ⟶ S) (d : S ⟶ B) (f : A ⟶ X) (g : X ⟶ B)
    [Epi q] [Mono d] [Epi f] [Mono g] (hS : ¬ IsZero S) (hX : ¬ IsZero X)
    (h : finrank K (A ⟶ B) = 1) : Nonempty (X ≅ S) := by
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one h (composition_ne_zero q d hS) (f ≫ g)
  have hc₀ : c ≠ 0 := by
    intro hz
    exact composition_ne_zero f g hX (by simpa only [hz,zero_smul] using hc.symm)
  let u : S ≅ S :=
    { hom := c • 𝟙 S
      inv := c⁻¹ • 𝟙 S
      hom_inv_id := by
        refine (Linear.smul_comp S S S c (𝟙 S) (c⁻¹ • 𝟙 S)).trans ?_
        rw [Category.id_comp, smul_smul, mul_inv_cancel₀ hc₀, one_smul]
      inv_hom_id := by
        refine (Linear.smul_comp S S S c⁻¹ (𝟙 S) (c • 𝟙 S)).trans ?_
        rw [Category.id_comp, smul_smul, inv_mul_cancel₀ hc₀, one_smul] }
  have hq : (q ≫ u.hom) ≫ d = f ≫ g := by
    change (q ≫ (c • 𝟙 S)) ≫ d = _
    rw [Linear.comp_smul, Category.comp_id, Linear.smul_comp, hc]
  letI : StrongEpi f := strongEpi_of_epi f
  letI : IsIso u.hom := u.isIso_hom
  letI : Epi u.hom := IsIso.epi_of_iso _
  letI : Epi (q ≫ u.hom) := epi_comp _ _
  letI : StrongEpi (q ≫ u.hom) := strongEpi_of_epi _
  exact ⟨image.isoStrongEpiMono f g rfl ≪≫ (image.isoStrongEpiMono (q ≫ u.hom) d hq).symm⟩
end LinearCategory

open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)

/-- The ordinary highest-weight argument used in Humphreys §7.7. -/
theorem isZero_or_simple (μ : H →ₗ[K] K) (X : CategoryO.{u,u,u} K L H (nPos H Δ))
    (f : NativeVermaExtensions.vermaObj H Δ μ ⟶ X)
    (g : X ⟶ HighestWeightDuality.dualVermaObj H Δ τ hτ μ) [Epi f] [Mono g] :
    IsZero X ∨ Nonempty (X ≅ NativeVermaExtensions.simpleObj H Δ μ) := by
  classical
  by_cases hX : IsZero X
  · exact Or.inl hX
  right
  let S := NativeVermaExtensions.simpleObj H Δ μ
  let q : NativeVermaExtensions.vermaObj H Δ μ ⟶ S :=
    (SimpleSelfExt.simpleQuotientSequence H Δ μ).g
  letI : Epi q := (SimpleSelfExt.simpleQuotientSequence_shortExact H Δ μ).epi_g
  let D := CategoryODuality.functor H Δ τ hτ
  letI : D.IsEquivalence := CategoryODuality.functor_isEquivalence H Δ τ hτ
  let e := StandardFiltrationCriterion.simpleDualIso H Δ τ hτ μ
  letI : IsIso e.inv := e.isIso_inv
  letI : Mono e.inv := IsIso.mono_of_iso _
  letI : Mono q.op :=
    ⟨fun a b h => Quiver.Hom.unop_inj ((cancel_epi q).mp (congrArg Quiver.Hom.unop h))⟩
  have hmono : Mono (D.map q.op) := inferInstance
  let d : S ⟶ HighestWeightDuality.dualVermaObj H Δ τ hτ μ :=
    e.inv ≫ D.map q.op
  letI : Mono d := ⟨fun a b h => by
    apply (cancel_mono e.inv).mp
    have hh : a ≫ e.inv ≫ D.map q.op = b ≫ e.inv ≫ D.map q.op := h
    exact hmono.right_cancellation (a ≫ e.inv) (b ≫ e.inv)
      ((Category.assoc a e.inv (D.map q.op)).trans
        (hh.trans (Category.assoc b e.inv (D.map q.op)).symm))⟩
  have hS : ¬ IsZero S := by
    intro hz
    have h := (IsZero.iff_id_eq_zero S).mp hz
    exact Verma.simpleGenerator_ne_zero H Δ μ
      (DFunLike.congr_fun (congrArg (fun a => a.hom.hom) h) (Verma.simpleGenerator H Δ μ))
  exact middle_iso q d f g hS hX
    (by simpa using StandardFiltration.native_verma_dualVerma_finrank H Δ τ hτ μ μ)

end BGG.VermaDualImage
