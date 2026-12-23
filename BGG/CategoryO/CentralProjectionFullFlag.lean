import BGG.CategoryO.CentralProjectionVermaFlags
import BGG.CategoryO.StandardFiltrationHomSteps
import BGG.CategoryO.StandardFiltrationCharacter

noncomputable section
namespace BGG.CentralProjectionFullFlag
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Center BGG.CentralProjectionVermaFlags
open scoped Classical BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing

section Counts
variable {A Λ M N E : Type*} [Ring A] {D : Λ → Type*} [∀ μ, AddCommGroup (D μ)]
  [∀ μ, Module A (D μ)] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup E] [Module A E]

theorem count_eq_sum (F : StandardFiltration (A := A) D M) (μ : Λ) :
    F.multiplicity μ = ∑ i, if F.label i = μ then 1 else 0 := by
  simp [StandardFiltration.multiplicity, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

theorem ofExact_count (F : StandardFiltration (A := A) D M) (G : StandardFiltration (A := A) D N)
    (f : M →ₗ[A] E) (q : E →ₗ[A] N) (hf : Function.Injective f) (hq : Function.Surjective q)
    (he : Function.Exact f q) (μ : Λ) :
    (StandardFiltration.ofExact F G f q hf hq he).multiplicity μ = F.multiplicity μ + G.multiplicity μ := by
  simp only [count_eq_sum]
  change (∑ i : Fin (F.length + G.length), if
    (if hi : i.val < F.length then F.label ⟨i.val, hi⟩ else G.label ⟨i.val-F.length, by omega⟩) = μ
    then 1 else 0) = _
  rw [Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp [Fin.castAdd]
  · apply Finset.sum_congr rfl
    intro i _
    simp [Fin.natAdd]
end Counts

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M] [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
local instance : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing
variable (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) → K)

theorem factor_count (μ ν : H →ₗ[K] K) : (factorFlag H Δ μ χ).multiplicity ν =
    if χ = (centralCharacter H Δ ν : _ → K) ∧ μ = ν then 1 else 0 := by
  by_cases he : μ = ν <;> try subst ν
  all_goals by_cases h : χ = (centralCharacter H Δ μ : _ → K) <;> simp_all [count_eq_sum, factorFlag, StandardFiltration.single, StandardFiltration.ofSubsingleton]

theorem exists_projectedFlag (hM : IsInCategoryO K L H (nPos H Δ) M)
    (F : VermaFiltration (M := M) H Δ) :
    ∃ G : VermaFiltration (M := generalizedCentralSpace (M := M) χ) H Δ,
      ∀ μ, G.multiplicity μ = if χ = (centralCharacter H Δ μ : _ → K) then F.multiplicity μ else 0 := by
  let c (i : ℕ) (μ : H →ₗ[K] K) := if hi : i < F.length then
    if χ = (centralCharacter H Δ μ : _ → K) ∧ F.label ⟨i,hi⟩ = μ then 1 else 0 else 0
  have hs (j : ℕ) (hj : j ≤ F.length) :
      ∃ G : VermaFiltration (M := generalizedCentralSpace (M := F.step j) χ) H Δ,
        ∀ μ, G.multiplicity μ = ∑ i ∈ Finset.range j, c i μ := by
    induction j with
    | zero =>
      haveI : Subsingleton (F.step 0) := by rw [F.zero]; infer_instance
      exact ⟨StandardFiltration.ofSubsingleton, fun μ => by simp [count_eq_sum, StandardFiltration.ofSubsingleton]⟩
    | succ j ih =>
      let i : Fin F.length := ⟨j, by omega⟩
      let T := (F.step j).comap (F.step (j+1)).subtype
      let f := Submodule.inclusion (F.step_le_successor j)
      let q := (F.factor i).toLinearMap.comp T.mkQ
      have hf := Submodule.inclusion_injective (F.step_le_successor j)
      have hq := (F.factor i).surjective.comp T.mkQ_surjective
      have he : Function.Exact f q := by
        intro x
        change F.factor i (T.mkQ x) = 0 ↔ ∃ y, f y = x
        rw [(F.factor i).map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨fun hx => ⟨⟨x.val,hx⟩, Subtype.ext rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩
      obtain ⟨G,hG⟩ := ih (by omega)
      refine ⟨extendFlag H Δ (F.label i) χ (hM.submodule _) (hM.submodule _) G f q hf hq he, ?_⟩
      intro μ
      calc
        _ = G.multiplicity μ + (factorFlag H Δ (F.label i) χ).multiplicity μ := by
          unfold extendFlag
          exact ofExact_count G _ (CentralProjectionExact.restrictMap f χ)
            (CentralProjectionExact.restrictMap q χ) _ _ _ μ
        _ = _ := by rw [hG, factor_count, Finset.sum_range_succ]
                    simp [c, i, show j < F.length by omega]
  obtain ⟨G,hG⟩ := hs F.length le_rfl
  let e := LinearEquiv.ofTop (F.step F.length) F.exhaustive
  let p := CentralProjectionExact.restrictMap e.toLinearMap χ
  have hp : Function.Bijective p := ⟨fun _ _ h => Subtype.ext (e.injective (congrArg (fun t : generalizedCentralSpace (M := M) χ => (t : M)) h)),
    CentralProjectionExact.restrict_surjective H Δ (hM.submodule _) hM _ e.surjective χ⟩
  refine ⟨G.transport (LinearEquiv.ofBijective p hp), ?_⟩
  intro μ
  rw [StandardFiltration.transport_multiplicity, hG, ← Fin.sum_univ_eq_sum_range, count_eq_sum]
  by_cases hm : χ = (centralCharacter H Δ μ : _ → K) <;> simp [c, hm]
end BGG.CentralProjectionFullFlag
