import BGG.CategoryO.IntegralTensorRetract
import BGG.CategoryO.DominantTensorExtension
import BGG.CategoryO.DominantVermaCount
import BGG.CategoryO.SocleSimpleHom
import BGG.Verma.SimplicityCriterion
import BGG.Verma.RootCosetSocle

/-! The integral socle multiplicity formula cited in Humphreys §4.8.
The argument uses the embedding of a regular dominant Verma into the
antidominant projective, followed by tensoring and a retract. -/
set_option Elab.async false
noncomputable section
namespace BGG.SocleCount
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO ProjectiveClassification Weight
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "Wt" => H →ₗ[K] K
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "ρ" => Center.rho H Δ
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "dot" => Center.dotAction H Δ
local notation "V" => vermaObject H Δ
local notation "S" => NativeVermaExtensions.simpleObj H Δ
local notation "P₀" => P H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000


open LoewySocleSeries
attribute [local instance] TensorCategoryAdjunction.dualModule TensorCategoryAdjunction.dualTower
  TensorCategoryAdjunction.dualComm

theorem integral_restriction (μ : Wt) (hμ : Center.IntegralWeight H Δ μ)
    {X : CategoryO.{u,u,u} K L H (nPos H Δ)}
    (d : Wt) (i : X ⟶ V d) [Mono i] (hi : i ≠ 0) :
    Function.Bijective (restrict H Δ d i (P₀ μ)) := by
  obtain ⟨F⟩ := P_has_vermaFiltration H Δ μ
  refine ⟨restrict_injective H Δ d i hi F,?_⟩
  obtain ⟨n,h,⟨r⟩⟩ := integral_tensor_retract H Δ μ hμ
  let E := Verma.SimpleQuotient H Δ (n • ρ)
  let : Module.Finite K E := Verma.simpleQuotient_finite_of_dominantIntegral H Δ (n • ρ)
    (Center.nsmul_rho_dominantIntegral H Δ n)
  exact extend_retract H Δ d i r (dominant_tensor_extend H Δ (Module.Dual K E) d i hi _ h)

variable (a d μ : H →ₗ[K] K)
local notation "orb" => integralDotOrbit H Δ a
local notation "L₀" => Verma.SimpleQuotient H Δ a

theorem simple_embedding (ha : ShiftedAntidominant H Δ a) (hd : d ∈ orb) :
    ∃ i : S a ⟶ V d, Mono i ∧ i ≠ 0 := by
  let hs := (Verma.simple_iff_no_positive_wall H Δ a).mpr ha
  have hc := (Verma.central_and_coset_eq_iff_stabilizer_dot H Δ d a).mpr hd
  obtain ⟨f,hf⟩ := Verma.embeds_of_simple_of_central_and_coset H Δ d a hs hc.1 hc.2
  let q := (Verma.maximalSubmodule H Δ a).mkQ
  have hq : Function.Injective q := LinearMap.injective_of_ne_zero (by
    intro hz
    exact Verma.simpleGenerator_ne_zero H Δ a (LinearMap.congr_fun hz (Verma.generator H Δ a)))
  let e := LinearEquiv.ofBijective q ⟨hq,(Verma.maximalSubmodule H Δ a).mkQ_surjective⟩
  let i : S a ⟶ V d := ObjectProperty.homMk (ModuleCat.ofHom (f.comp e.symm.toLinearMap))
  have hi : Function.Injective i.hom.hom := hf.comp e.symm.injective
  refine ⟨i,(categoryO_mono_iff_injective H (nPos H Δ) i).mpr hi,?_⟩
  intro hi0
  apply Verma.simpleGenerator_ne_zero H Δ a
  apply hi
  rw [hi0]
  rfl

theorem multiplicity (hint : Center.IntegralWeight H Δ a)
    (ha : ShiftedAntidominant H Δ a) (hm : μ ∈ orb)
    (hd : d ∈ orb) (hdom : Verma.ShiftedDominant H Δ d)
    (F : VermaFiltration (M := (P₀ μ).obj) H Δ) :
    Nonempty (socle U (P₀ μ).obj ≃ₗ[U] (Fin (F.multiplicity d) → L₀)) := by
  obtain ⟨n,_,⟨e⟩⟩ := ProjectiveAntidominantSocle.socle_direct_sum H Δ a μ ha hm
  obtain ⟨i,hi,hi0⟩ := simple_embedding H Δ a d ha hd
  have hμ : Center.IntegralWeight H Δ μ := by
    obtain ⟨g,hg,rfl⟩ := hm
    have hg' : g ∈ Center.simpleReflectionGroup H Δ := by
      rw [Center.simpleReflectionGroup_eq_weylGroup]
      exact hg.1
    exact CategoryO.integralWeight_dotAction H Δ ⟨g,hg'⟩ a hint
  let t := LinearEquiv.ofBijective _ (integral_restriction H Δ μ hμ d i hi0)
  have he : F.multiplicity d = n := (dimension H Δ d hdom _ F).symm.trans
    (t.finrank_eq.trans (socle_rank H Δ a (P₀ μ) e))
  rw [he]
  exact ⟨e⟩

theorem stroppel (hint : Center.IntegralWeight H Δ a)
    (ha : ShiftedAntidominant H Δ a) (hm : μ ∈ orb)
    (hd : d ∈ orb) (hdom : Verma.ShiftedDominant H Δ d) :
    let n := (characterMultiplicity H Δ (NativeVermaExtensions.vermaObj H Δ d).property μ).toNat
    Nonempty (socle U (P₀ μ).obj ≃ₗ[U] (Fin n → L₀)) := by
  obtain ⟨F⟩ := P_has_vermaFiltration H Δ μ
  have he := multiplicity H Δ a d μ hint ha hm hd hdom F
  rw [Reciprocity.bgg_reciprocity_nat H Δ μ d F] at he
  exact he

end BGG.SocleCount
