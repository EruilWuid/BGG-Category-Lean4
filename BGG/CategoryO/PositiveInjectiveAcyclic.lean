import BGG.Verma.DualVermaCohomology
import BGG.Lie.CEAcyclicCoefficients
import BGG.CategoryO.ProjectiveFlags
import BGG.CategoryO.StandardFiltrationHomSteps
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-! Positive nilradical cohomology is acyclic on the native injectives of category O. -/

noncomputable section

namespace BGG.CategoryO.PositiveInjectiveAcyclic

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open LieAlgebra.IsKilling BGG.Lie.RootTriangular CEAcyclicCoefficients
open scoped ModuleCat.Algebra Classical

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Verma.lieRingModule Verma.lieModule
attribute [local instance] Verma.DualCochainCoefficients.restrictedPositive
  Verma.DualCochainCoefficients.restrictedPositiveTower Verma.DualCochainCoefficients.restrictedPositiveComm

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "U₊" => UniversalEnvelopingAlgebra K (nPos H Δ)
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "hτ" => Chevalley.rootAntiInvolution_cartan H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

/-- Restrict a native object along the actual positive enveloping inclusion. -/
abbrev restrictPositive : CategoryO.{u,u,u} K L H (nPos H Δ) ⥤ ModuleCat.{u} U₊ :=
  categoryOInclusion K L H (nPos H Δ) ⋙
    ModuleCat.restrictScalars (PBW.envelopingMap (nPos H Δ).incl).toRingHom

local notation "J" => restrictPositive H Δ
local notation "D" => CategoryODuality.functor H Δ (Chevalley.rootAntiInvolution H Δ)
  (Chevalley.rootAntiInvolution_cartan H Δ)

/-- Acyclicity transports across an actual coefficient-module isomorphism. -/
theorem acyclic_of_iso {X Y : ModuleCat.{u} U₊} (e : X ≅ Y)
    (hY : PositiveAcyclic (K := K) (L := nPos H Δ) Y) :
    PositiveAcyclic (K := K) (L := nPos H Δ) X := by
  apply CEAcyclicCoefficients.of_retract e.hom.hom e.inv.hom _ hY
  exact congrArg (fun a : X ⟶ X => a.hom) e.hom_inv_id

/-- A zero object gives only zero cochains. -/
theorem acyclic_of_zero (X : ModuleCat.{u} U₊) (hX : IsZero X) :
    PositiveAcyclic (K := K) (L := nPos H Δ) X := by
  letI := ModuleCat.subsingleton_of_isZero hX
  intro n f _
  have h : f = 0 := Subsingleton.elim _ _
  exact ⟨0,by rw [h,map_zero]⟩

/-- The actual dual Verma in category O is acyclic after positive restriction. -/
theorem dualVerma_acyclic (μ : H →ₗ[K] K) :
    PositiveAcyclic (K := K) (L := nPos H Δ)
      ((J).obj ((D).obj (op (NativeVermaExtensions.vermaObj H Δ μ)))) := by
  let Q := Verma.DualCochainCoefficients.Restricted H Δ μ
  let X := (J).obj ((D).obj (op (NativeVermaExtensions.vermaObj H Δ μ)))
  let e : X ≃ₗ[U₊] Q := LinearEquiv.refl _ _
  apply CEAcyclicCoefficients.of_retract e.toLinearMap e.symm.toLinearMap _ (Verma.DualVermaCohomology.exists_primitive H Δ μ)
  exact LinearMap.ext fun x => e.symm_apply_apply x

/-- Dualizing any actual Verma filtration yields positive acyclicity. -/
theorem dual_acyclic_of_flag (X : CategoryO.{u,u,u} K L H (nPos H Δ))
    (F : VermaFiltration (M := X.obj) H Δ) :
    PositiveAcyclic (K := K) (L := nPos H Δ) ((J).obj ((D).obj (op X))) := by
  have hs (n : ℕ) (hn : n ≤ F.length) :
      PositiveAcyclic (K := K) (L := nPos H Δ)
        ((J).obj ((D).obj (op (StandardFiltration.flagStepObj H Δ X F n)))) := by
    induction n with
    | zero =>
      let S := StandardFiltration.flagStepObj H Δ X F 0
      haveI : Subsingleton (F.step 0) := by rw [F.zero]; infer_instance
      have hz : IsZero S := by
        apply (IsZero.iff_id_eq_zero _).mpr
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact Subsingleton.elim _ _
      exact acyclic_of_zero H Δ _ (Functor.map_isZero (D ⋙ J) hz.op)
    | succ n ih =>
      let i : Fin F.length := ⟨n,by omega⟩
      let S := StandardFiltration.flagStepSequence H Δ X F i
      let T := S.op.map (D)
      have ht : T.ShortExact :=
        (StandardFiltration.flagStepSequence_shortExact H Δ X F i).op.map_of_exact (D)
      apply CEAcyclicCoefficients.of_short_exact ((J).map T.f).hom ((J).map T.g).hom
        ((categoryO_mono_iff_injective H (nPos H Δ) T.f).mp ht.mono_f)
        ((categoryO_epi_iff_surjective H (nPos H Δ) T.g).mp ht.epi_g)
        (NativeVermaExtensions.shortExact_function_exact H Δ ht)
      · exact dualVerma_acyclic H Δ (F.label i)
      · exact ih (by omega)
  let last := StandardFiltration.flagStepObj H Δ X F F.length
  let e : last ≅ X := ObjectProperty.isoMk _
    ((LinearEquiv.ofTop (F.step F.length) F.exhaustive).toModuleIso)
  exact acyclic_of_iso H Δ ((D ⋙ J).mapIso e.op) (hs F.length le_rfl)

/-- Every native injective in O is acyclic for ordinary positive nilradical cohomology. -/
theorem injective_acyclic (I : CategoryO.{u,u,u} K L H (nPos H Δ)) [Injective I] :
    PositiveAcyclic (K := K) (L := nPos H Δ) ((J).obj I) := by
  let P := (D).obj (op I)
  have hOpp : Injective I ↔ Projective (op I) := CategoryTheory.Injective.injective_iff_projective_op
  letI : Projective (op I) := hOpp.mp inferInstance
  letI : Projective P := ((CategoryODuality.equivalence H Δ (τ) (hτ)).map_projective_iff (op I)).mpr inferInstance
  obtain ⟨F⟩ := projective_has_vermaFiltration H Δ P
  let e := CategoryODuality.evalIso H Δ (τ) (hτ) I
  exact acyclic_of_iso H Δ ((J).mapIso e) (dual_acyclic_of_flag H Δ P F)

end BGG.CategoryO.PositiveInjectiveAcyclic