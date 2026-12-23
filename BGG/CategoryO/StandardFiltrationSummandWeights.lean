import BGG.CategoryO.StandardFiltrationSummandMaximal

set_option maxHeartbeats 4000000
noncomputable section
namespace BGG.StandardFiltration
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

local instance : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing

/-- Every actual nonzero weight in a Verma-filtered module lies below a flag label. -/
theorem weight_le_label (F : VermaFiltration (M:=M) H Δ) (χ : H →ₗ[K] K) (v : M)
    (hv : ∀ h : H, UniversalEnvelopingAlgebra.ι K (h:L) • v = χ h • v) (hn : v ≠ 0) :
    ∃ i : Fin F.length, WeightLE (k:=K) (fun j : Δ.support => (rootSystem H).root j) χ (F.label i) := by
  have aux : ∀ n ≤ F.length, v ∈ F.step n →
      ∃ i : Fin F.length, WeightLE (k:=K) (fun j : Δ.support => (rootSystem H).root j) χ (F.label i) := by
    intro n
    induction n with
    | zero =>
      intro _ hm
      rw [F.zero] at hm
      exact (hn hm).elim
    | succ n ih =>
      intro hnl hm
      by_cases hm0 : v ∈ F.step n
      · exact ih (by omega) hm0
      let i : Fin F.length := ⟨n,by omega⟩
      let Q := F.step (n+1)
      let P := (F.step n).comap Q.subtype
      let f := (F.factor i).toLinearMap.comp P.mkQ
      have hf0 : f ⟨v,hm⟩ ≠ 0 := by
        intro hz
        have he : P.mkQ ⟨v,hm⟩ = 0 := (F.factor i).injective (hz.trans (map_zero (F.factor i)).symm)
        exact hm0 ((Submodule.Quotient.mk_eq_zero P).mp he)
      refine ⟨i, Verma.weight_le_highest_of_surjective H Δ (F.label i) LinearMap.id Function.surjective_id ?_ hf0⟩
      intro h
      calc
        _ = f (UniversalEnvelopingAlgebra.ι K (h:L) • (⟨v,hm⟩ : Q)) := (f.map_smul _ _).symm
        _ = f (χ h • (⟨v,hm⟩ : Q)) := congrArg f (Subtype.ext (hv h))
        _ = χ h • f ⟨v,hm⟩ := (f.restrictScalars K).map_smul _ _
  exact aux F.length le_rfl (F.mem_final v)

/-- Every flag label is an actual occurring weight in a category-O module. -/
theorem label_occurs (F : VermaFiltration (M:=M) H Δ)
    (hO : IsInCategoryO K L H (nPos H Δ) M) (i : Fin F.length) :
    ∃ v : M, v ≠ 0 ∧ ∀ h : H,
      UniversalEnvelopingAlgebra.ι K (h:L) • v = F.label i h • v := by
  let Q := F.step (i.val+1)
  let P := (F.step i.val).comap Q.subtype
  let f := (F.factor i).toLinearMap.comp P.mkQ
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=Q)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=Q)
  letI := Verma.lieRingModule H Δ (F.label i)
  letI := Verma.lieModule H Δ (F.label i)
  have hf : Function.Surjective f := (F.factor i).surjective.comp P.mkQ_surjective
  have hgen : Verma.generator H Δ (F.label i) ∈ LieModule.weightSpace (Verma.Space H Δ (F.label i)) (F.label i) :=
    (LieModule.mem_weightSpace _ _).mpr (HighestWeightQuotient.cartan_generator _ _ _)
  obtain ⟨v,hv,he⟩ := exists_weight_preimage (hO.submodule Q).2.1
    ((envelopingLinearMapToLie f).restrictLie H) hf (F.label i) hgen
  refine ⟨v.val, ?_, ?_⟩
  · intro hz
    have hz' : v = 0 := Subtype.ext hz
    have h0 : Verma.generator H Δ (F.label i) = 0 := by rw [← he,hz',map_zero]
    exact Verma.generator_ne_zero H Δ (F.label i) h0
  · intro h
    exact congrArg Subtype.val ((LieModule.mem_weightSpace _ _).mp hv h)

/-- A vector at a maximal flag-label weight is genuinely a highest-weight vector. -/
theorem highest_of_maximal_label (F : VermaFiltration (M:=M) H Δ) (μ : H →ₗ[K] K)
    (hmax : ∀ i : Fin F.length,
      WeightLE (k:=K) (fun j : Δ.support => (rootSystem H).root j) μ (F.label i) → μ = F.label i)
    (v : M) (hv : ∀ h : H, UniversalEnvelopingAlgebra.ι K (h:L) • v = μ h • v) :
    HighestWeightQuotient.IsHighestWeight H (nPos H Δ) μ v := by
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  have he (i : Δ.support) : ⁅(generatorBasis H Δ).e i,v⁆ = 0 := by
    by_contra hn
    have hwt := lie_mem_weightSpace_of_root H ((generatorBasis H Δ).baseSupp i) μ
      ((generatorBasis H Δ).e i) (fun h => ((generatorBasis H Δ).baseSupp_apply_smul_e i h).symm)
      ((LieModule.mem_weightSpace _ _).mpr hv)
    obtain ⟨j,hj⟩ := F.weight_le_label H Δ _ _ ((LieModule.mem_weightSpace _ _).mp hwt) hn
    rw [generatorBasis_baseSupp] at hj
    have hstep := weightLE_add_simpleRoot (k:=K) (fun i : Δ.support => (rootSystem H).root i) μ i
    have hμ := hmax j (weightLE_trans hstep hj)
    rw [← hμ] at hj
    have hz := weightLE_antisymm Δ.linearIndepOn_root hstep hj
    have hz' : (rootSystem H).root i = 0 := add_left_cancel (hz.symm.trans (add_zero μ).symm)
    exact Δ.linearIndepOn_root.ne_zero i.property hz'
  refine ⟨?_,hv⟩
  intro x
  exact lie_eq_zero_of_mem_lieSpan_generators (generatorBasis H Δ).e v he x.property
end BGG.StandardFiltration

