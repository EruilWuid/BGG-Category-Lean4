import BGG.Verma.BorelJordanPlane
import BGG.Verma.BorelInductionFiltration

/-! Exact induction of the Jordan extension, together with its distinguished vectors. -/
noncomputable section
namespace BGG.BorelJordan
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "B" => bPos H Δ
local notation "UB" => UniversalEnvelopingAlgebra K (B)
local notation "χ" => Verma.borelCharacter H Δ
local notation "C" => BorelFlag.CharacterSpace H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable (μ ν : H →ₗ[K] K)
local notation "ιB" => PBW.envelopingMap (LieSubalgebra.incl (bPos H Δ))
local notation "Vm" => Verma.Space H Δ μ
local notation "J" => Plane H Δ μ ν
local notation "v₀" => Verma.generator H Δ μ
local notation "φ" => Verma.inducedCharacterEquiv H Δ μ

/-- The middle module is the balanced tensor product, with its induced left action. -/
abbrev Middle := Induction.Space (V := J) ιB

def embed : Vm →ₗ[U] Middle H Δ μ ν :=
  (Induction.map ιB (inj H Δ μ ν)).comp (φ).symm.toLinearMap

def quotient : Middle H Δ μ ν →ₗ[U] Vm :=
  (φ).toLinearMap.comp (Induction.map ιB (proj H Δ μ ν))

theorem induced_exact :
    Function.Injective (embed H Δ μ ν) ∧ Function.Surjective (quotient H Δ μ ν) ∧
    Function.Exact (embed H Δ μ ν) (quotient H Δ μ ν) := by
  obtain ⟨hi,hp,he⟩ := short_exact H Δ μ ν
  have hi' := Induction.borel_map_injective H Δ _ hi
  have hp' := Induction.map_surjective ιB _ hp
  have he' := Induction.borel_map_exact H Δ _ _ he
  refine ⟨hi'.comp (φ).symm.injective, (φ).surjective.comp hp', ?_⟩
  intro x
  change (φ) (Induction.map ιB (proj H Δ μ ν) x) = 0 ↔
    ∃ v, Induction.map ιB (inj H Δ μ ν) ((φ).symm v) = x
  rw [(φ).map_eq_zero_iff,he' x]
  exact ⟨fun ⟨v,hv⟩ => ⟨φ v, by rw [LinearEquiv.symm_apply_apply,hv]⟩,
    fun ⟨v,hv⟩ => ⟨(φ).symm v,hv⟩⟩

theorem line_unit : φ (Induction.unit ιB (show C μ from (1 : K))) = v₀ := by
  let := CharacterQuotient.characterModule (χ μ)
  exact Verma.inducedBorelEquiv_generator H Δ μ

/-- The second standard basis vector lifted into the induced module. -/
def liftVector : Middle H Δ μ ν := Induction.unit ιB (pair H Δ μ ν 0 1)

theorem quotient_lift : quotient H Δ μ ν (liftVector H Δ μ ν) = v₀ :=
  line_unit H Δ μ

theorem embed_generator :
    embed H Δ μ ν (v₀) = Induction.unit ιB (pair H Δ μ ν 1 0) := by
  change Induction.map ιB (inj H Δ μ ν) ((φ).symm (v₀)) = _
  rw [← line_unit H Δ μ,LinearEquiv.symm_apply_apply]
  rfl

theorem cartan_pair (h : H) (s t : K) :
    UniversalEnvelopingAlgebra.ι K (Lie.Triangular.cartanToBorel (generatorBasis H Δ) h) •
      pair H Δ μ ν s t = pair H Δ μ ν (μ h * s + ν h * t) (μ h * t) := by
  rw [iota_pair]
  simp only [Verma.borelCharacter, Lie.Triangular.borelCharacter_cartan]

theorem positive_pair (x : nPos H Δ) (s t : K) :
    UniversalEnvelopingAlgebra.ι K (Lie.Triangular.positiveToBorel (generatorBasis H Δ) x) •
      pair H Δ μ ν s t = 0 := by
  rw [iota_pair]
  simp only [Verma.borelCharacter, Lie.Triangular.borelCharacter_positive,zero_mul,add_zero]
  rfl

/-- The Cartan defect of the lift is exactly the embedded generator times ν(h). -/
theorem cartan_lift (h : H) :
    UniversalEnvelopingAlgebra.ι K (h : L) • liftVector H Δ μ ν =
      μ h • liftVector H Δ μ ν + ν h • embed H Δ μ ν (v₀) := by
  let z := Lie.Triangular.cartanToBorel (generatorBasis H Δ) h
  have he : UniversalEnvelopingAlgebra.ι K (h : L) =
      ιB (UniversalEnvelopingAlgebra.ι K z) := (PBW.envelopingMap_iota (bPos H Δ).incl z).symm
  let a := pair H Δ μ ν 0 1
  have hd : UniversalEnvelopingAlgebra.ι K z • a =
      μ h • a + ν h • pair H Δ μ ν 1 0 := by
    unfold z a
    rw [cartan_pair]
    change (μ h * 0 + ν h * 1, μ h * 1) = μ h • ((0,1) : K × K) + ν h • ((1,0) : K × K)
    simp
  rw [he,embed_generator]
  change ιB _ • Induction.tensor ιB 1 a = _
  rw [Induction.smul_tensor,mul_one,← one_mul (ιB _),Induction.tensor_balance,hd]
  change Induction.unit ιB (μ h • a + ν h • pair H Δ μ ν 1 0) = _
  rw [map_add,map_smul,map_smul]
  rfl

end BGG.BorelJordan
