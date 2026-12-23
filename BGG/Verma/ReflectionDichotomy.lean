import BGG.Verma.RootOrderEmbedding

/-! The two alternatives in §4.5, with the original embedding hypotheses.
Integrality of the shifted source coordinate follows from the embedding. -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Weight BGG.Lie.RootTriangular
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "Φ" => rootSystem H
local notation "Wt" => H →ₗ[K] K
local notation "ρ" => Center.rho H Δ
local notation "dot" => Center.dotAction H Δ
local notation "ref" => RootPairing.Equiv.reflection (rootSystem H)
local notation "leW" => WeightLE (k:=K) (fun i : Δ.support => RootPairing.root (rootSystem H) i)
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem le_of_embeds (μ lam : Wt) (e : Embeds H Δ μ lam) : leW μ lam := by
  obtain ⟨f,hf⟩ := e
  apply highestWeight_le_of_hom_ne_zero H Δ f
  intro hz
  exact generator_ne_zero H Δ μ (hf ((LinearMap.congr_fun hz _).trans f.map_zero.symm))

theorem reflected_embedding_iff (lam : Wt) (a : H.root) (ha : Δ.IsPos a) :
    Embeds H Δ (dot (ref a) lam) lam ↔ leW (dot (ref a) lam) lam :=
  ⟨le_of_embeds H Δ _ _,embeds_root_of_le H Δ lam a ha⟩

theorem reflection_dichotomy (lam μ : Wt) (i : Δ.support) (n : ℤ)
    (hn : (lam+ρ) ((Φ).coroot i) = (n:K))
    (hμ : Embeds H Δ (dot (ref i) μ) μ) (e : Embeds H Δ μ lam) :
    (n ≤ 0 → Embeds H Δ lam (dot (ref i) lam)) ∧
    (0 < n → Embeds H Δ (dot (ref i) μ) (dot (ref i) lam) ∧ Embeds H Δ (dot (ref i) lam) lam) := by
  have hc : (Φ).coroot i = (generatorBasis H Δ).h' i := (Subtype.ext (generatorBasis_h H Δ i)).symm
  have hα : Δ.IsPos i := Δ.isPos_of_mem_support i.property
  obtain ⟨m,hm⟩ := wall_of_reflection_le H Δ μ i hα (le_of_embeds H Δ _ _ hμ)
  have he (ξ : Wt) : (ξ+ρ) ((Φ).coroot i) = ξ ((generatorBasis H Δ).h' i) + 1 := by
    rw [LinearMap.add_apply, hc, Center.rho_coroot]
  have hl : lam ((generatorBasis H Δ).h' i) = ((n-1 : ℤ):K) := by
    rw [he] at hn
    rw [Int.cast_sub,Int.cast_one,← hn,add_sub_cancel_right]
  have hm' : μ ((generatorBasis H Δ).h' i) = (m:K) - 1 := by
    rw [he] at hm
    rw [← hm,add_sub_cancel_right]
  simp only [Center.dotAction_simpleReflection]
  constructor
  · intro hn'
    exact embeds_simpleDot_of_nonpositive H Δ lam i (n-1) (by omega) hl
  · intro hn'
    refine ⟨embeds_simpleDot_transfer H Δ lam μ i (n-1) hl m hm' e,?_⟩
    apply embeds_simpleDot_of_nat H Δ lam i (n-1).toNat
    rw [hl,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]

end BGG.Verma
