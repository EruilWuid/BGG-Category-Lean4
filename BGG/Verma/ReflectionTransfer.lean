import BGG.Verma.Indecomposable
import BGG.Enveloping.NilpotentOre
import Mathlib.Algebra.Lie.Weights.Chain

/-! Transfer of Verma embeddings through an integral simple reflection. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] lieRingModule lieModule
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The actual negative simple-root generator has nilpotent adjoint action on L. -/
theorem negativeSimple_ad_nilpotent (i : Δ.support) :
    IsNilpotent (LieAlgebra.ad K L ((generatorBasis H Δ).f i)) := by
  let : IsAddTorsionFree L := .of_isTorsionFree K L
  apply LieAlgebra.isNilpotent_ad_of_mem_rootSpace H
    (χ := fun h => -((generatorBasis H Δ).baseSupp i h))
  · intro hz
    have hh := congrFun hz ((generatorBasis H Δ).h' i)
    simp only [Pi.zero_apply, (generatorBasis H Δ).baseSupp_apply_h',
      (generatorBasis H Δ).A_diag_eq_two] at hh
    norm_num at hh
  · apply LieModule.weightSpace_le_genWeightSpace
    rw [LieModule.mem_weightSpace]
    intro h
    have hh := (generatorBasis H Δ).baseSupp_apply_smul_f i h
    simpa only [neg_neg, neg_smul] using congrArg (fun x : L => -x) hh.symm

/-- Adjoint nilpotence of this root generator extends to local nilpotence on U(L). -/
theorem negativeSimple_inner_ad_locally_nilpotent (i : Δ.support)
    (u : UniversalEnvelopingAlgebra K L) :
    ∃ k : ℕ, (LieAlgebra.ad K (UniversalEnvelopingAlgebra K L)
      (UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).f i)) ^ k) u = 0 := by
  obtain ⟨k,hk⟩ := negativeSimple_ad_nilpotent H Δ i
  apply BGG.enveloping_induction (C := fun u =>
    ∃ k : ℕ, (LieAlgebra.ad K (UniversalEnvelopingAlgebra K L)
      (UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).f i)) ^ k) u = 0)
    ?_ ?_ ?_ ?_ u
  · intro r
    refine ⟨1, ?_⟩
    simp only [pow_one, LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket]
    exact sub_eq_zero.mpr (Algebra.commutes r _).symm
  · intro y
    refine ⟨k, ?_⟩
    rw [Enveloping.inner_ad_pow_iota, hk, LinearMap.zero_apply, map_zero]
  · intro a b ha hb
    exact Enveloping.inner_ad_locally_nilpotent_mul _ a b ha hb
  · intro a b ha hb
    exact Enveloping.end_locally_nilpotent_add _ a b ha hb

/-- Arbitrarily high lowering powers enter the actual simple-reflection image. -/
theorem exists_lower_pow_mem_reflection_range (lam : H →ₗ[K] K) (i : Δ.support)
    (n : ℕ) (hlam : lam ((generatorBasis H Δ).h' i) = (n : K))
    (v : Space H Δ lam) (b : ℕ) :
    ∃ t : ℕ, b ≤ t ∧
      UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).f i) ^ t • v ∈
        LinearMap.range (Center.reflectionVermaHom H Δ lam i n hlam) := by
  obtain ⟨u,rfl⟩ := RelationQuotient.exists_smul_generator
    (highestWeightRelations H (nPos H Δ) lam) v
  obtain ⟨k,hk⟩ := negativeSimple_inner_ad_locally_nilpotent H Δ i u
  obtain ⟨a,ha⟩ := Enveloping.pow_mul_right_divisible_of_inner_ad
    (UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).f i)) u k (n+1+b) hk
  refine ⟨k+(n+1+b), by omega, ?_⟩
  rw [← mul_smul, ha, mul_smul, Nat.add_comm (n+1) b, pow_add, mul_smul,
    ← Center.lowerVector_eq_pow_smul]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  exact ⟨generator H Δ _, Center.reflectionVermaHom_generator H Δ lam i n hlam⟩

/-- The sl2 raising identity descends membership to the first singular power. -/
theorem hom_lowerVector_mem_reflection_range (lam μ : H →ₗ[K] K) (i : Δ.support)
    (n m : ℕ) (hlam : lam ((generatorBasis H Δ).h' i) = (n : K))
    (hμ : μ ((generatorBasis H Δ).h' i) = (m : K))
    (f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] Space H Δ lam) :
    f (Center.lowerVector H Δ μ i (m+1)) ∈
      LinearMap.range (Center.reflectionVermaHom H Δ lam i n hlam) := by
  let P := LinearMap.range (Center.reflectionVermaHom H Δ lam i n hlam)
  have descend (r : ℕ) (hr : m < r)
      (hv : f (Center.lowerVector H Δ μ i (r+1)) ∈ P) :
      f (Center.lowerVector H Δ μ i r) ∈ P := by
    have he := (Center.generator_primitive H Δ μ i).lie_e_pow_succ_toEnd_f r
    change UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e i) •
      Center.lowerVector H Δ μ i (r+1) =
        (((r : K)+1) * (μ ((generatorBasis H Δ).h' i) - (r : K))) •
          Center.lowerVector H Δ μ i r at he
    rw [hμ] at he
    have hh := congrArg f he
    rw [map_smul, f.map_smul_of_tower] at hh
    have hc : (((r : K)+1) * ((m : K)-(r : K))) ≠ 0 := by
      apply mul_ne_zero
      · exact_mod_cast (Nat.succ_ne_zero r)
      · exact sub_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_lt hr))
    apply (P.restrictScalars K).smul_mem_iff hc |>.mp
    rw [← hh]
    exact P.smul_mem _ hv
  obtain ⟨t,ht,hv⟩ := exists_lower_pow_mem_reflection_range H Δ lam i n hlam
    (f (generator H Δ μ)) (m+1)
  have hv' : f (Center.lowerVector H Δ μ i t) ∈ P := by
    rw [Center.lowerVector_eq_pow_smul, map_smul]
    exact hv
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
  have go : ∀ d : ℕ, f (Center.lowerVector H Δ μ i (m+1+d)) ∈ P →
      f (Center.lowerVector H Δ μ i (m+1)) ∈ P := by
    intro d
    induction d with
    | zero => simpa only [Nat.add_zero] using id
    | succ d ih =>
      intro hd
      apply ih
      apply descend (m+1+d) (by omega)
      exact hd
  exact go d hv'

/-- A nonzero Verma map transfers through both actual integral simple-reflection embeddings. -/
theorem exists_reflection_transfer (lam μ : H →ₗ[K] K) (i : Δ.support)
    (n m : ℕ) (hlam : lam ((generatorBasis H Δ).h' i) = (n : K))
    (hμ : μ ((generatorBasis H Δ).h' i) = (m : K))
    (f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] Space H Δ lam) (hf : f ≠ 0) :
    ∃ g : Space H Δ (μ - ((m+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i) →ₗ[UniversalEnvelopingAlgebra K L]
      Space H Δ (lam - ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i),
      g ≠ 0 ∧ (Center.reflectionVermaHom H Δ lam i n hlam).comp g =
        f.comp (Center.reflectionVermaHom H Δ μ i m hμ) := by
  let q := Center.reflectionVermaHom H Δ lam i n hlam
  have hq : Function.Injective q := reflectionVermaHom_injective H Δ lam i n hlam
  obtain ⟨v,hv⟩ := hom_lowerVector_mem_reflection_range H Δ lam μ i n m hlam hμ f
  have hw := Center.lowerVector_isHighestWeight H Δ μ i m hμ
  have hvw : HighestWeightQuotient.IsHighestWeight H (nPos H Δ)
      (μ - ((m+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i) v := by
    constructor
    · intro x
      apply hq
      rw [map_smul, map_zero]
      change UniversalEnvelopingAlgebra.ι K (x : L) • q v = 0
      rw [hv, ← map_smul, hw.1 x, map_zero]
    · intro h
      apply hq
      rw [map_smul, q.map_smul_of_tower]
      change UniversalEnvelopingAlgebra.ι K (h : L) • q v = _ • q v
      rw [hv, ← map_smul, hw.2 h, f.map_smul_of_tower]
  let g := HighestWeightQuotient.lift H (nPos H Δ) _ hvw
  have hg : g (generator H Δ _) = v := HighestWeightQuotient.lift_generator _ _ _ _
  refine ⟨g, ?_, ?_⟩
  · intro hz
    have hv0 : v = 0 := hg.symm.trans (LinearMap.congr_fun hz _)
    have hh : f (Center.lowerVector H Δ μ i (m+1)) = 0 := by
      rw [← hv, hv0, map_zero]
    exact Center.lowerVector_ne_zero H Δ μ i (m+1)
      (hom_injective H Δ f hf (hh.trans (map_zero f).symm))
  · apply HighestWeightQuotient.hom_ext
    change q (g (generator H Δ _)) = f ((Center.reflectionVermaHom H Δ μ i m hμ) (generator H Δ _))
    rw [hg, Center.reflectionVermaHom_generator]
    exact hv

end BGG.Verma




