import BGG.Verma.ReflectionTransfer
import BGG.Center.DotInvariant

/-! Integral-wall directions and iteration of actual Verma embeddings. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] lieRingModule lieModule
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- An embedding is witnessed by an injective map of the actual Verma modules. -/
def Embeds (μ lam : H →ₗ[K] K) : Prop :=
  ∃ f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] Space H Δ lam,
    Function.Injective f

/-- Identity maps witness reflexivity. -/
theorem Embeds.refl (μ : H →ₗ[K] K) : Embeds H Δ μ μ :=
  ⟨LinearMap.id, Function.injective_id⟩

/-- Composition of the actual injective maps witnesses transitivity. -/
theorem Embeds.trans {μ ν lam : H →ₗ[K] K}
    (h₁ : Embeds H Δ μ ν) (h₂ : Embeds H Δ ν lam) : Embeds H Δ μ lam := by
  obtain ⟨f,hf⟩ := h₁
  obtain ⟨g,hg⟩ := h₂
  exact ⟨g.comp f, hg.comp hf⟩

/-- Simple dot reflection is involutive on every weight. -/
theorem simpleDotWeight_involutive (i : Δ.support) (μ : H →ₗ[K] K) :
    Center.simpleDotWeight H Δ i (Center.simpleDotWeight H Δ i μ) = μ := by
  let : IsAddTorsionFree L := .of_isTorsionFree K L
  ext h
  simp only [Center.simpleDotWeight, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, LieAlgebra.Basis.baseSupp_apply_h', LieAlgebra.Basis.A_diag_eq_two,
    Int.cast_ofNat]
  ring

/-- Nonnegative integral coroot values give a downward simple-reflection embedding. -/
theorem embeds_simpleDot_of_nat (μ : H →ₗ[K] K) (i : Δ.support) (n : ℕ)
    (hμ : μ ((generatorBasis H Δ).h' i) = (n : K)) :
    Embeds H Δ (Center.simpleDotWeight H Δ i μ) μ := by
  have he : Center.simpleDotWeight H Δ i μ =
      μ - ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i := by
    simp only [Center.simpleDotWeight, hμ, Nat.cast_add, Nat.cast_one]
  rw [he]
  exact ⟨Center.reflectionVermaHom H Δ μ i n hμ,
    reflectionVermaHom_injective H Δ μ i n hμ⟩

/-- Humphreys 4.5(a): a nonpositive shifted integral wall reverses the embedding direction. -/
theorem embeds_simpleDot_of_nonpositive (μ : H →ₗ[K] K) (i : Δ.support)
    (z : ℤ) (hz : z ≤ -1) (hμ : μ ((generatorBasis H Δ).h' i) = (z : K)) :
    Embeds H Δ μ (Center.simpleDotWeight H Δ i μ) := by
  let : IsAddTorsionFree L := .of_isTorsionFree K L
  by_cases he : z = -1
  · have hw : Center.simpleDotWeight H Δ i μ = μ := by
      simp [Center.simpleDotWeight, hμ, he]
    rw [hw]
    exact Embeds.refl H Δ μ
  · have hnonneg : 0 ≤ -z-2 := by omega
    have hν : Center.simpleDotWeight H Δ i μ ((generatorBasis H Δ).h' i) =
        (((-z-2).toNat : ℕ) : K) := by
      have hcast : (((-z-2).toNat : ℕ) : K) = ((-z-2 : ℤ) : K) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg
      rw [Center.simpleDotWeight_apply_coroot, hμ, LieAlgebra.Basis.A_diag_eq_two,
        Int.cast_ofNat, hcast]
      push_cast
      ring
    have h := embeds_simpleDot_of_nat H Δ (Center.simpleDotWeight H Δ i μ) i _ hν
    rwa [simpleDotWeight_involutive] at h

/-- On every integral simple wall one of the two actual embedding directions exists. -/
theorem embeds_simpleDot_dichotomy (μ : H →ₗ[K] K) (i : Δ.support)
    (hint : ∃ z : ℤ, μ ((generatorBasis H Δ).h' i) = (z : K)) :
    Embeds H Δ (Center.simpleDotWeight H Δ i μ) μ ∨
      Embeds H Δ μ (Center.simpleDotWeight H Δ i μ) := by
  obtain ⟨z,hz⟩ := hint
  by_cases hpos : 0 ≤ z
  · left
    apply embeds_simpleDot_of_nat H Δ μ i z.toNat
    rw [hz, ← Int.toNat_of_nonneg hpos]
    norm_cast
  · right
    exact embeds_simpleDot_of_nonpositive H Δ μ i z (by omega) hz

/-- The already constructed nonzero transfer gives an actual embedding on positive walls. -/
theorem embeds_simpleDot_transfer_of_nat (lam μ : H →ₗ[K] K) (i : Δ.support)
    (n m : ℕ) (hlam : lam ((generatorBasis H Δ).h' i) = (n : K))
    (hμ : μ ((generatorBasis H Δ).h' i) = (m : K)) (hf : Embeds H Δ μ lam) :
    Embeds H Δ (Center.simpleDotWeight H Δ i μ) (Center.simpleDotWeight H Δ i lam) := by
  obtain ⟨f,hf⟩ := hf
  have hf0 : f ≠ 0 := by
    intro hz
    exact generator_ne_zero H Δ μ (hf ((LinearMap.congr_fun hz _).trans (map_zero f).symm))
  obtain ⟨g,hg,-⟩ := exists_reflection_transfer H Δ lam μ i n m hlam hμ f hf0
  have hi := hom_injective H Δ g hg
  simp only [Center.simpleDotWeight, hlam, hμ]
  have hn : (n : K)+1 = ((n+1 : ℕ) : K) := by push_cast; rfl
  have hm : (m : K)+1 = ((m+1 : ℕ) : K) := by push_cast; rfl
  rw [hn,hm]
  exact ⟨g,hi⟩

/-- At the singular wall, raising descends all the way to the generator. -/
theorem hom_generator_mem_reflection_range_of_neg_one (lam μ : H →ₗ[K] K)
    (i : Δ.support) (n : ℕ) (hlam : lam ((generatorBasis H Δ).h' i) = (n : K))
    (hμ : μ ((generatorBasis H Δ).h' i) = -1)
    (f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] Space H Δ lam) :
    f (generator H Δ μ) ∈ LinearMap.range (Center.reflectionVermaHom H Δ lam i n hlam) := by
  let P := LinearMap.range (Center.reflectionVermaHom H Δ lam i n hlam)
  have descend (r : ℕ) (hv : f (Center.lowerVector H Δ μ i (r+1)) ∈ P) :
      f (Center.lowerVector H Δ μ i r) ∈ P := by
    have he := (Center.generator_primitive H Δ μ i).lie_e_pow_succ_toEnd_f r
    change UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e i) •
      Center.lowerVector H Δ μ i (r+1) =
        (((r : K)+1) * (μ ((generatorBasis H Δ).h' i) - (r : K))) •
          Center.lowerVector H Δ μ i r at he
    rw [hμ] at he
    have hh := congrArg f he
    rw [map_smul, f.map_smul_of_tower] at hh
    have hn : (r : K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    have hc : (((r : K)+1) * (-1-(r : K))) ≠ 0 := by
      apply mul_ne_zero hn
      rw [show (-1 : K)-(r : K) = -((r : K)+1) by ring]
      exact neg_ne_zero.mpr hn
    apply (P.restrictScalars K).smul_mem_iff hc |>.mp
    rw [← hh]
    exact P.smul_mem _ hv
  obtain ⟨t,-,hv⟩ := exists_lower_pow_mem_reflection_range H Δ lam i n hlam
    (f (generator H Δ μ)) 0
  have hv' : f (Center.lowerVector H Δ μ i t) ∈ P := by
    rw [Center.lowerVector_eq_pow_smul, map_smul]
    exact hv
  have go : ∀ t : ℕ, f (Center.lowerVector H Δ μ i t) ∈ P → f (generator H Δ μ) ∈ P := by
    intro t
    induction t with
    | zero => simpa only [Center.lowerVector_zero] using id
    | succ t ih => exact fun ht => ih (descend t ht)
  exact go t hv'

/-- Singular source walls also transfer through a positive target wall. -/
theorem embeds_simpleDot_transfer_of_neg_one (lam μ : H →ₗ[K] K)
    (i : Δ.support) (n : ℕ) (hlam : lam ((generatorBasis H Δ).h' i) = (n : K))
    (hμ : μ ((generatorBasis H Δ).h' i) = -1) (hf : Embeds H Δ μ lam) :
    Embeds H Δ (Center.simpleDotWeight H Δ i μ) (Center.simpleDotWeight H Δ i lam) := by
  obtain ⟨f,hf⟩ := hf
  let q := Center.reflectionVermaHom H Δ lam i n hlam
  have hq : Function.Injective q := reflectionVermaHom_injective H Δ lam i n hlam
  obtain ⟨v,hv⟩ := hom_generator_mem_reflection_range_of_neg_one H Δ lam μ i n hlam hμ f
  have hvw : HighestWeightQuotient.IsHighestWeight H (nPos H Δ) μ v := by
    constructor
    · intro x
      apply hq
      rw [map_smul, map_zero]
      change UniversalEnvelopingAlgebra.ι K (x : L) • q v = 0
      rw [hv, ← map_smul, HighestWeightQuotient.positive_generator, map_zero]
    · intro h
      apply hq
      rw [map_smul, q.map_smul_of_tower]
      change UniversalEnvelopingAlgebra.ι K (h : L) • q v = _ • q v
      rw [hv, ← map_smul, HighestWeightQuotient.cartan_generator, f.map_smul_of_tower]
  let g := HighestWeightQuotient.lift H (nPos H Δ) μ hvw
  have hg : g (generator H Δ μ) = v := HighestWeightQuotient.lift_generator _ _ _ _
  have hg0 : g ≠ 0 := by
    intro hz
    have hv0 : v = 0 := hg.symm.trans (LinearMap.congr_fun hz _)
    have hh : f (generator H Δ μ) = 0 := by rw [← hv, hv0, map_zero]
    exact generator_ne_zero H Δ μ (hf (hh.trans (map_zero f).symm))
  have heμ : Center.simpleDotWeight H Δ i μ = μ := by simp [Center.simpleDotWeight, hμ]
  have helam : Center.simpleDotWeight H Δ i lam =
      lam - ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i := by
    simp only [Center.simpleDotWeight, hlam, Nat.cast_add, Nat.cast_one]
  rw [heμ,helam]
  exact ⟨g,hom_injective H Δ g hg0⟩

/-- Complete one-step transfer for integral target walls and nonnegative shifted source walls. -/
theorem embeds_simpleDot_transfer (lam μ : H →ₗ[K] K) (i : Δ.support)
    (z : ℤ) (hlam : lam ((generatorBasis H Δ).h' i) = (z : K))
    (m : ℕ) (hμ : μ ((generatorBasis H Δ).h' i) = (m : K)-1)
    (hf : Embeds H Δ μ lam) :
    Embeds H Δ (Center.simpleDotWeight H Δ i μ) (Center.simpleDotWeight H Δ i lam) := by
  by_cases hz : 0 ≤ z
  · have hn : lam ((generatorBasis H Δ).h' i) = (z.toNat : K) := by
      rw [hlam, ← Int.toNat_of_nonneg hz]
      norm_cast
    cases m with
    | zero =>
      apply embeds_simpleDot_transfer_of_neg_one H Δ lam μ i z.toNat hn _ hf
      simpa using hμ
    | succ m =>
      apply embeds_simpleDot_transfer_of_nat H Δ lam μ i z.toNat m hn _ hf
      simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hμ
  · have hleft : Embeds H Δ (Center.simpleDotWeight H Δ i μ) μ := by
      cases m with
      | zero =>
        have he : Center.simpleDotWeight H Δ i μ = μ := by simp [Center.simpleDotWeight, hμ]
        rw [he]
        exact Embeds.refl H Δ μ
      | succ m =>
        apply embeds_simpleDot_of_nat H Δ μ i m
        simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hμ
    exact (hleft.trans H Δ hf).trans H Δ
      (embeds_simpleDot_of_nonpositive H Δ lam i z (by omega) hlam)

end BGG.Verma

