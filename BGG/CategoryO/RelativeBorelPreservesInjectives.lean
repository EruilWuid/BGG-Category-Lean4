import BGG.CategoryO.RelativeBorelDualInjective
import BGG.CategoryO.ProjectiveFlags
import BGG.CategoryO.StandardFiltrationHomSteps

/-! Native injectives restrict to injectives of the Borel weight category. -/

noncomputable section

namespace BGG.RelativeBorel

open CategoryTheory CategoryTheory.Limits Opposite
open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical

universe u v

section Split

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An extension of two injectives is injective, using the actual splitting of the sequence. -/
theorem injective_of_short_exact {S : ShortComplex C} (hS : S.ShortExact)
    [Injective S.X₁] [Injective S.X₃] : Injective S.X₂ where
  factors := by
    intro X Y g i hi
    let s := hS.splittingOfInjective
    obtain ⟨a,ha⟩ := Injective.factors (g ≫ s.r) i
    obtain ⟨b,hb⟩ := Injective.factors (g ≫ S.g) i
    refine ⟨a ≫ S.f + b ≫ s.s,?_⟩
    calc
      _ = (i ≫ a) ≫ S.f + (i ≫ b) ≫ s.s := by simp only [Preadditive.comp_add,Category.assoc]
      _ = g := by rw [ha,hb,Category.assoc,Category.assoc,← Preadditive.comp_add,s.id,Category.comp_id]

end Split

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "D" => CategoryODuality.functor H Δ (Chevalley.rootAntiInvolution H Δ)
  (Chevalley.rootAntiInvolution_cartan H Δ)
local notation "R" => fromO H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

/-- A native dual with a Verma-flag predual restricts to a relative Borel injective. -/
theorem injective_of_dual_flag (P : CategoryO.{u,u,u} K L H (nPos H Δ))
    (F : VermaFiltration (M := P.obj) H Δ) :
    Injective ((R).obj ((D).obj (op P))) := by
  have induction_step (n : ℕ) (hn : n ≤ F.length) :
      Injective ((R).obj ((D).obj (op (StandardFiltration.flagStepObj H Δ P F n)))) := by
    induction n with
    | zero =>
      let X := StandardFiltration.flagStepObj H Δ P F 0
      haveI : Subsingleton (F.step 0) := by rw [F.zero]; infer_instance
      have hz : IsZero X := by
        apply (IsZero.iff_id_eq_zero _).mpr
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact Subsingleton.elim _ _
      exact (Functor.map_isZero (D ⋙ R) hz.op).injective
    | succ n ih =>
      let i : Fin F.length := ⟨n,by omega⟩
      let S := StandardFiltration.flagStepSequence H Δ P F i
      let T := S.op.map (D ⋙ R)
      have ht : T.ShortExact :=
        (StandardFiltration.flagStepSequence_shortExact H Δ P F i).op.map_of_exact (D ⋙ R)
      letI : Injective T.X₁ := RelativeBorelDual.restricted_injective H Δ (F.label i)
      letI : Injective T.X₃ := ih (by omega)
      exact injective_of_short_exact ht
  let last := StandardFiltration.flagStepObj H Δ P F F.length
  let e : last ≅ P := ObjectProperty.isoMk _
    ((LinearEquiv.ofTop (F.step F.length) F.exhaustive).toModuleIso)
  exact (induction_step F.length le_rfl).of_iso ((D ⋙ R).mapIso e.op).symm

/-- The restriction of an actual native injective is injective in the Borel weight category. -/
theorem fromO_injective (I : CategoryO.{u,u,u} K L H (nPos H Δ)) [Injective I] :
    Injective ((R).obj I) := by
  let P := (D).obj (op I)
  have hOpp : Injective I ↔ Projective (op I) := CategoryTheory.Injective.injective_iff_projective_op
  letI : Projective (op I) := hOpp.mp inferInstance
  let dual := CategoryODuality.equivalence H Δ (Chevalley.rootAntiInvolution H Δ)
    (Chevalley.rootAntiInvolution_cartan H Δ)
  letI : Projective P := (dual.map_projective_iff (op I)).mpr inferInstance
  obtain ⟨F⟩ := CategoryO.projective_has_vermaFiltration H Δ P
  let e := CategoryODuality.evalIso H Δ (Chevalley.rootAntiInvolution H Δ)
    (Chevalley.rootAntiInvolution_cartan H Δ) I
  exact (injective_of_dual_flag H Δ P F).of_iso ((R).mapIso e).symm

end BGG.RelativeBorel