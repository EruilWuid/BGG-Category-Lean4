import BGG.Verma.ShiftedDominantEmbeddings
import BGG.Lie.FiniteRepresentationSemisimple
import BGG.CategoryO.AntidominantTensorInjective
import BGG.CategoryO.ProjectiveFlagBound
import BGG.CategoryO.ProjectiveEnoughVerma
import BGG.CategoryO.TranslationRootCosetFlag

/-! Integral projective covers are retracts of finite tensor images of dominant Vermas. -/

set_option Elab.async false
noncomputable section

namespace BGG.SocleCount

open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular CategoryO TranslationFunctors
open scoped ModuleCat.Algebra TensorProduct Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TensorCategoryAdjunction.dualModule TensorCategoryAdjunction.dualTower
  TensorCategoryAdjunction.dualComm

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "Wt" => H →ₗ[K] K
local notation "ρ" => Center.rho H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
set_option maxRecDepth 1650

/-- A sufficiently positive integral multiple of rho shifts any integral weight into
the ordinary dominant chamber. -/
theorem exists_dominant_rho_shift (mu : Wt) (hmu : Center.IntegralWeight H Δ mu) :
    ∃ n : ℕ, DominantIntegral H Δ (mu+n • ρ) := by
  classical
  choose a ha using hmu
  let n := Finset.univ.sup (fun j : Δ.support => (a j).natAbs)
  refine ⟨n,?_⟩
  intro j
  have hnj : (a j).natAbs ≤ n :=
    Finset.le_sup (s := Finset.univ) (f := fun j : Δ.support => (a j).natAbs) (Finset.mem_univ j)
  have hn : 0 ≤ a j + n := by omega
  refine ⟨(a j+n).toNat,?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hn,Int.cast_add,LinearMap.add_apply,← ha j]
  simp

/-- Every integral projective cover is a retract of a dual tensor of
a dominant Verma by a finite simple representation. -/
theorem integral_tensor_retract (mu : Wt)
    (hmu : Center.IntegralWeight H Δ mu) :
    ∃ (n : ℕ) (hm : DominantIntegral H Δ (mu+n • ρ)),
      let E := Verma.SimpleQuotient H Δ (n • ρ)
      letI : Module.Finite K E := Verma.simpleQuotient_finite_of_dominantIntegral H Δ (n • ρ)
        (Center.nsmul_rho_dominantIntegral H Δ n)
      Nonempty (Retract (ProjectiveClassification.P H Δ mu)
        ((tensorFunctor H Δ (Module.Dual K E)).obj (vermaObject H Δ (mu+n • ρ)))) := by
  obtain ⟨n,hn⟩ := exists_dominant_rho_shift H Δ mu hmu
  let ν := n • ρ
  let lam := mu+ν
  let E := Verma.SimpleQuotient H Δ ν
  letI : Module.Finite K E := Verma.simpleQuotient_finite_of_dominantIntegral H Δ ν
    (Center.nsmul_rho_dominantIntegral H Δ n)
  let V := vermaObject H Δ lam
  let Y := (tensorFunctor H Δ (Module.Dual K E)).obj V
  let Lmu := NativeVermaExtensions.simpleObj H Δ mu
  let v := Verma.simpleGenerator H Δ ν
  have hv : HighestWeightQuotient.IsHighestWeight H (nPos H Δ) ν v := by
    refine ⟨?_, Verma.simpleGenerator_weight H Δ ν⟩
    intro x
    change UniversalEnvelopingAlgebra.ι K (x:L) •
      (Verma.maximalSubmodule H Δ ν).mkQ (Verma.generator H Δ ν) = 0
    rw [← map_smul,HighestWeightQuotient.positive_generator,map_zero]
  have hs := TensorVermaSurjection.exists_surjection_of_character H Δ lam (-ν)
    (Verma.highestWeightDualCharacterQuotient H Δ ν v hv)
    (Verma.highestWeightDualCharacterQuotient_surjective H Δ ν v hv
      (Verma.simpleGenerator_ne_zero H Δ ν))
  have he : lam + -ν = mu := add_neg_cancel_right _ _
  rw [he] at hs
  obtain ⟨q,hq⟩ := hs
  letI := tensorEnvelopingModule (K := K) (L := L) (M := Module.Dual K E) (N := Verma.Space H Δ lam)
  let e : Y.obj ≃ₗ[U] (Module.Dual K E ⊗[K] Verma.Space H Δ lam) :=
    tensorEnvelopingEquiv (K := K) (L := L)
      (LinearEquiv.refl U (Module.Dual K E)) (LinearEquiv.refl U (Verma.Space H Δ lam))
  let g : Y.obj →ₗ[U] Lmu.obj :=
    (Verma.maximalSubmodule H Δ mu).mkQ.comp (q.comp e.toLinearMap)
  have hg : Function.Surjective g :=
    (Verma.maximalSubmodule H Δ mu).mkQ_surjective.comp (hq.comp e.surjective)
  let q' : Y ⟶ Lmu := ObjectProperty.homMk (ModuleCat.ofHom g)
  have hP : Projective Y := by
    have hV := CategoryO.verma_projective_in_categoryO H Δ lam
      (fun u hu => by
        have hs' := FiniteRepresentation.dominantIntegral_add H Δ hn (Center.rho_dominantIntegral H Δ)
        let w : (rootSystem H).weylGroup := u
        obtain ⟨d,hd⟩ := Verma.ShiftedDominantEmbeddings.orbit_embeds H Δ lam hs' w
        have hdn : d ≠ 0 := by
          intro hz
          exact Verma.generator_ne_zero H Δ _ (hd ((DFunLike.congr_fun hz _).trans d.map_zero.symm))
        have hl := Verma.highestWeight_le_of_hom_ne_zero H Δ d hdn
        exact weightLE_antisymm Δ.linearIndepOn_root hl hu)
    exact AntidominantTensorInjective.tensor_projective H Δ (Module.Dual K E) V hV
  let : Projective Y := hP
  obtain ⟨u,hu⟩ := Reciprocity.projective_surjects_cover H Δ Y mu q' hg
  letI : Epi u := (categoryO_epi_iff_surjective H (nPos H Δ) u).mpr hu
  letI : Projective (ProjectiveClassification.P H Δ mu) := ProjectiveClassification.P_projective H Δ mu
  obtain ⟨i,hi⟩ := Projective.factors (𝟙 (ProjectiveClassification.P H Δ mu)) u
  exact ⟨n,hn,⟨⟨i,u,hi⟩⟩⟩

end BGG.SocleCount
