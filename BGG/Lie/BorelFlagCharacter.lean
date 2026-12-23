import BGG.Lie.BorelFlag
import BGG.Weight.ExactCharacter
import BGG.CategoryO.StandardFiltrationMultiplicity

/-! Weight multiplicities count the actual one-dimensional factors of Borel flags. -/
noncomputable section
set_option synthInstance.checkSynthOrder false
open Classical
namespace BGG.BorelFlag
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
variable {M N : Type*} [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K (bPos H Δ)) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K (bPos H Δ)) M] [SMulCommClass (UniversalEnvelopingAlgebra K (bPos H Δ)) K M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K (bPos H Δ)) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K (bPos H Δ)) N] [SMulCommClass (UniversalEnvelopingAlgebra K (bPos H Δ)) K N]

local instance borelRingAction : LieRingModule (bPos H Δ) M :=
  lieRingModuleOfEnveloping (k := K) (g := bPos H Δ) (M := M)
local instance borelLieAction : LieModule K (bPos H Δ) M :=
  lieModuleOfEnveloping (k := K) (g := bPos H Δ) (M := M)
local instance cartanRingAction : LieRingModule H M :=
  LieRingModule.compLieHom M (cartanInclusion H Δ)
local instance cartanLieAction : LieModule K H M :=
  LieModule.compLieHom M (cartanInclusion H Δ)

/-- Ordinary Cartan weight multiplicities of the actual Borel action. -/
def cartanCharacter (M : Type*) [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K (bPos H Δ)) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K (bPos H Δ)) M] [SMulCommClass (UniversalEnvelopingAlgebra K (bPos H Δ)) K M] : (H →ₗ[K] K) → ℕ :=
  weightCharacter (M := M)

def cartanMap (f : M →ₗ[(UniversalEnvelopingAlgebra K (bPos H Δ))] N) : M →ₗ⁅K,H⁆ N :=
  { f.restrictScalars K with
    map_lie' := fun {h m} => f.map_smul (UniversalEnvelopingAlgebra.ι K (cartanInclusion H Δ h)) m }

theorem cartanCharacter_equiv (e : M ≃ₗ[(UniversalEnvelopingAlgebra K (bPos H Δ))] N) :
    cartanCharacter H Δ M = cartanCharacter H Δ N := by
  funext χ
  let f := weightSpaceMap (cartanMap H Δ e.toLinearMap) χ
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (e.injective (congrArg Subtype.val h))
    · intro y
      exact ⟨weightSpaceMap (cartanMap H Δ e.symm.toLinearMap) χ y,
        Subtype.ext (e.apply_symm_apply _)⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq

theorem cartanCharacter_submodule_add_quotient [Module.Finite K M]
    (hw : HasEnvelopingWeights H Δ (M := M)) (Q : Submodule (UniversalEnvelopingAlgebra K (bPos H Δ)) M)
    (χ : H →ₗ[K] K) :
    cartanCharacter H Δ M χ = cartanCharacter H Δ Q χ + cartanCharacter H Δ (M ⧸ Q) χ := by
  apply weightCharacter_add_of_exact (cartanMap H Δ Q.subtype) (cartanMap H Δ Q.mkQ)
    Q.subtype_injective Q.mkQ_surjective _ hw χ
  ext m
  change (∃ q : Q, (q : M) = m) ↔ Q.mkQ m = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨q, hq⟩ => hq ▸ q.property, fun hm => ⟨⟨m,hm⟩,rfl⟩⟩

/-- Every vector of a canonical Borel character has its prescribed Cartan weight. -/
theorem character_lie (μ : H →ₗ[K] K) (h : H) (r : CharacterSpace H Δ μ) :
    ⁅h, r⁆ = μ h • r := by
  change K at r
  change CharacterQuotient.character (Verma.borelCharacter H Δ μ)
    (UniversalEnvelopingAlgebra.ι K (cartanInclusion H Δ h)) * r = μ h * r
  rw [CharacterQuotient.character_iota]
  exact congrArg (fun s : K => s * r)
    (BGG.Lie.Triangular.borelCharacter_cartan (generatorBasis H Δ) μ h)

/-- The one-dimensional character satisfies the explicit ordinary Cartan-weight hypothesis. -/
theorem character_hasWeights (μ : H →ₗ[K] K) :
    HasEnvelopingWeights H Δ (M := CharacterSpace H Δ μ) := by
  apply LieSubmodule.iSup_toSubmodule_eq_top.mp
  apply top_unique
  intro r _
  exact (le_iSup (fun χ : H →ₗ[K] K =>
    (LieModule.weightSpace (CharacterSpace H Δ μ) χ).toSubmodule) μ)
      ((LieModule.mem_weightSpace μ r).mpr (fun h => character_lie H Δ μ h r))
theorem cartanCharacter_character (μ χ : H →ₗ[K] K) :
    cartanCharacter H Δ (CharacterSpace H Δ μ) χ = if μ = χ then 1 else 0 := by
  classical
  let b : Module.Basis Unit K (CharacterSpace H Δ μ) := Module.Basis.singleton Unit K
  have hb : ∀ i h, ⁅h, b i⁆ = μ h • b i := by
    intro i h
    let r : K := b i
    change CharacterQuotient.character (Verma.borelCharacter H Δ μ)
      (UniversalEnvelopingAlgebra.ι K (cartanInclusion H Δ h)) * r = μ h * r
    rw [CharacterQuotient.character_iota]
    exact congrArg (fun s : K => s * r)
      (BGG.Lie.Triangular.borelCharacter_cartan (generatorBasis H Δ) μ h)
  have he := weightCharacter_eq_card_basis b (fun _ => μ) hb χ
  by_cases h : μ = χ <;> simpa [cartanCharacter, Nat.card_eq_fintype_card, Fintype.card_subtype, h] using he

local instance finiteSubmodule [Module.Finite K M] (S : Submodule (UniversalEnvelopingAlgebra K (bPos H Δ)) M) : Module.Finite K S :=
  Module.Finite.of_injective (S.subtype.restrictScalars K) S.subtype_injective

variable (F : StandardFiltration (A := (UniversalEnvelopingAlgebra K (bPos H Δ))) (CharacterSpace H Δ) M)

def factorCoefficient (n : ℕ) (χ : H →ₗ[K] K) : ℕ :=
  if hi : n < F.length then if F.label ⟨n,hi⟩ = χ then 1 else 0 else 0

theorem character_step [Module.Finite K M] (hw : HasEnvelopingWeights H Δ (M := M))
    (n : ℕ) (hn : n ≤ F.length) (χ : H →ₗ[K] K) :
    cartanCharacter H Δ (F.step n) χ = ∑ i ∈ Finset.range n, factorCoefficient H Δ F i χ := by
  induction n with
  | zero =>
    have : Subsingleton (F.step 0) := by rw [F.zero]; infer_instance
    simp [cartanCharacter, weightCharacter, Module.finrank_zero_of_subsingleton]
  | succ n ih =>
    have hlt : n < F.length := Nat.lt_of_succ_le hn
    have hadd := cartanCharacter_submodule_add_quotient H Δ
      (hw.submodule H Δ (F.step (n+1))) ((F.step n).comap (F.step (n+1)).subtype) χ
    have hleft := congrFun (cartanCharacter_equiv H Δ
      (Submodule.comapSubtypeEquivOfLe (F.step_le_successor n))) χ
    have hright := congrFun (cartanCharacter_equiv H Δ (F.factor ⟨n,hlt⟩)) χ
    rw [cartanCharacter_character] at hright
    rw [hadd, hleft, hright, ih (Nat.le_of_succ_le hn), Finset.sum_range_succ]
    simp only [factorCoefficient, dite_eq_left hlt]

/-- The label multiplicity of any actual Borel character flag is exactly the ordinary
Cartan weight-space dimension. Thus these multiplicities are independent of the flag. -/
theorem multiplicity_eq_cartanCharacter [Module.Finite K M]
    (hw : HasEnvelopingWeights H Δ (M := M)) (χ : H →ₗ[K] K) :
    F.multiplicity χ = cartanCharacter H Δ M χ := by
  classical
  have hs := character_step H Δ F hw F.length le_rfl χ
  have ht := congrFun (cartanCharacter_equiv H Δ
    (LinearEquiv.ofTop (F.step F.length) F.exhaustive)) χ
  rw [ht] at hs
  rw [hs, ← Fin.sum_univ_eq_sum_range]
  simp only [factorCoefficient, dite_eq_left (Fin.isLt _)]
  simp [StandardFiltration.multiplicity, Nat.card_eq_fintype_card, Fintype.card_subtype]

end BGG.BorelFlag





