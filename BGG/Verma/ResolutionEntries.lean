import BGG.Verma.WeakBGGCoverNonzero
import BGG.Weight.WeylBruhatGauge

/-! Scalar coordinates for arbitrary maps between the prescribed BGG terms.
The coefficients are measured in the same fixed embeddings of all summands
into the dominant Verma module. No hypothesis of exactness is imposed yet. -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma.ResolutionMaps
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open WeakBGGCanonicalBiproduct WeakBGGScalarMatrix BGG.Weight
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "len" => RootWords.length (rootSystem H) Δ
local notation "ℓ" => weylLength H Δ
local notation "w₀" => RootWords.longest (rootSystem H) Δ
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false


abbrev Differentials := ∀ n : ℕ, term H Δ lam (n+1) ⟶ term H Δ lam n

def ExactAbove (D : Differentials H Δ lam) : Prop :=
  ∀ n, Function.Exact (D (n+1)).hom.hom (D n).hom.hom

variable (D : Differentials H Δ lam)

def part {n : ℕ} (w : Layer H Δ (n+1)) (v : Layer H Δ n) :
    summand H Δ lam w ⟶ summand H Δ lam v :=
  biproduct.ι _ w ≫ D n ≫ biproduct.π _ v

theorem part_ext (E : Differentials H Δ lam)
    (h : ∀ n (w : Layer H Δ (n+1)) (v : Layer H Δ n),
      part H Δ lam D w v = part H Δ lam E w v) : D = E := by
  funext n
  apply biproduct.hom_ext' _ _
  intro w
  apply biproduct.hom_ext _ _
  intro v
  rw [Category.assoc,Category.assoc]
  exact h n w v

private theorem scalar_exists {n : ℕ} (w : Layer H Δ (n+1)) (v : Layer H Δ n) :
    ∃ c : K, (anchor H Δ lam hlam v.val).comp (part H Δ lam D w v).hom.hom =
      c • anchor H Δ lam hlam w.val :=
  hom_eq_scalar_of_ne_zero H Δ _ _ _ (anchor_ne_zero H Δ lam hlam w.val) _

def coefficient {n : ℕ} (w : Layer H Δ (n+1)) (v : Layer H Δ n) : K :=
  (scalar_exists H Δ lam hlam D w v).choose

theorem anchor_part {n : ℕ} (w : Layer H Δ (n+1)) (v : Layer H Δ n) :
    (anchor H Δ lam hlam v.val).comp (part H Δ lam D w v).hom.hom =
      coefficient H Δ lam hlam D w v • anchor H Δ lam hlam w.val :=
  (scalar_exists H Δ lam hlam D w v).choose_spec

theorem coefficient_zero_iff {n : ℕ} (w : Layer H Δ (n+1)) (v : Layer H Δ n) :
    coefficient H Δ lam hlam D w v = 0 ↔ part H Δ lam D w v = 0 := by
  have h := anchor_part H Δ lam hlam D w v
  constructor
  · intro hz
    rw [hz, zero_smul] at h
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply anchor_injective H Δ lam hlam v.val
    have hx := DFunLike.congr_fun h x
    change anchor H Δ lam hlam v.val ((part H Δ lam D w v).hom.hom x) = 0 at hx
    change anchor H Δ lam hlam v.val ((part H Δ lam D w v).hom.hom x) =
      anchor H Δ lam hlam v.val 0
    rw [hx, map_zero]
  · intro hz
    rw [hz] at h
    apply smul_left_injective K (anchor_ne_zero H Δ lam hlam w.val)
    calc
      _ = (anchor H Δ lam hlam v.val).comp 0 := h.symm
      _ = 0 := LinearMap.comp_zero _
      _ = _ := (zero_smul K _).symm


theorem coefficient_ext (E : Differentials H Δ lam)
    (h : ∀ n (w : Layer H Δ (n+1)) (v : Layer H Δ n),
      coefficient H Δ lam hlam D w v = coefficient H Δ lam hlam E w v) : D = E := by
  apply part_ext
  intro n w v
  have he := anchor_part H Δ lam hlam D w v
  rw [h n w v,← anchor_part] at he
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact anchor_injective H Δ lam hlam v.val (DFunLike.congr_fun he x)

theorem coefficient_support {n : ℕ} (w : Layer H Δ (n+1)) (v : Layer H Δ n)
    (h : coefficient H Δ lam hlam D w v ≠ 0) : WeylBruhatLE H Δ v.val w.val := by
  have hn : (part H Δ lam D w v).hom.hom ≠ 0 := by
    intro hz
    apply h
    apply (coefficient_zero_iff H Δ lam hlam D w v).mpr
    apply ObjectProperty.hom_ext
    exact ModuleCat.hom_ext hz
  exact (dominant_strongLinkage_iff_weylBruhatLE H Δ hlam w.val v.val).mp
    ((embeds_iff_strongLinkage H Δ _ _).mp ⟨_,hom_injective H Δ _ hn⟩)

end BGG.Verma.ResolutionMaps
