import BGG.Verma.InCategoryO
import BGG.Verma.Support
import BGG.CategoryO.WeightExact
import BGG.CategoryO.Simple

/-! Splitting extensions onto Verma modules inside category O. -/
noncomputable section
namespace BGG
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular LieModule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L E : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]

/-- A weight lift of the Verma generator splits a surjection whenever its kernel
has no weights immediately above the highest weight. The middle module is genuinely in O. -/
theorem IsInCategoryO.verma_surjection_splits_of_kernel_weights
    (hE : IsInCategoryO K L H (nPos H Δ) E) (μ : H →ₗ[K] K)
    (q : E →ₗ[UniversalEnvelopingAlgebra K L] Verma.Space H Δ μ) (hq : Function.Surjective q)
    (hker : ∀ (i : Δ.support) (v : E), q v = 0 →
      (∀ h : H, UniversalEnvelopingAlgebra.ι K (h:L) • v =
        (μ + (generatorBasis H Δ).baseSupp i) h • v) → v = 0) :
    ∃ s : Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] E,
      q.comp s = LinearMap.id := by
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=E)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=E)
  let := Verma.lieRingModule H Δ μ
  let := Verma.lieModule H Δ μ
  have hgen : Verma.generator H Δ μ ∈ weightSpace (Verma.Space H Δ μ) μ :=
    (mem_weightSpace _ _).mpr (HighestWeightQuotient.cartan_generator H (nPos H Δ) μ)
  obtain ⟨v,hv,hqv⟩ := exists_weight_preimage hE.2.1
    ((envelopingLinearMapToLie q).restrictLie H) hq μ hgen
  change q v = Verma.generator H Δ μ at hqv
  have he (i : Δ.support) : ⁅(generatorBasis H Δ).e i,v⁆ = 0 := by
    apply hker i
    · change q (UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e i) • v) = 0
      rw [map_smul, hqv]
      exact HighestWeightQuotient.positive_generator H (nPos H Δ) μ
        ⟨(generatorBasis H Δ).e i, LieSubalgebra.subset_lieSpan (Set.mem_range_self i)⟩
    · intro h
      change ⁅(h:L),⁅(generatorBasis H Δ).e i,v⁆⁆ = _
      have hr : ⁅(h:L), (generatorBasis H Δ).e i⁆ =
          (generatorBasis H Δ).baseSupp i h • (generatorBasis H Δ).e i :=
        ((generatorBasis H Δ).baseSupp_apply_smul_e i h).symm
      rw [leibniz_lie, hr, smul_lie]
      have hvh := (mem_weightSpace μ v).mp hv h
      change ⁅(h:L),v⁆ = μ h • v at hvh
      rw [hvh, lie_smul, LinearMap.add_apply, add_smul, add_comm]
  have hhighest : HighestWeightQuotient.IsHighestWeight H (nPos H Δ) μ v := by
    constructor
    · intro x
      change ⁅(x:L),v⁆ = 0
      have hx : (x:L) ∈ LieSubalgebra.lieSpan K L (Set.range (generatorBasis H Δ).e) := x.property
      generalize hxv : (x:L) = y at hx ⊢
      clear hxv x
      induction hx using LieSubalgebra.lieSpan_induction with
      | mem y hy => obtain ⟨i,rfl⟩ := hy; exact he i
      | zero => exact zero_lie _
      | add x y _ _ hx hy => rw [add_lie, hx, hy, add_zero]
      | smul r x _ hx => rw [smul_lie, hx, smul_zero]
      | lie x y _ _ hx hy => rw [lie_lie, hx, hy, lie_zero, lie_zero, sub_zero]
    · exact (mem_weightSpace μ v).mp hv
  refine ⟨HighestWeightQuotient.lift H (nPos H Δ) μ hhighest, ?_⟩
  apply HighestWeightQuotient.hom_ext H (nPos H Δ) μ
  change q (HighestWeightQuotient.lift H (nPos H Δ) μ hhighest
    (HighestWeightQuotient.generator H (nPos H Δ) μ)) = _
  rw [HighestWeightQuotient.lift_generator]
  exact hqv

/-- Every self-extension of a Verma module whose middle term lies in O splits.
This is the short-exact-sequence form of Ext¹_O(M(μ), M(μ)) = 0. -/
theorem IsInCategoryO.verma_self_extension_splits
    (hE : IsInCategoryO K L H (nPos H Δ) E) (μ : H →ₗ[K] K)
    (f : Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] E)
    (q : E →ₗ[UniversalEnvelopingAlgebra K L] Verma.Space H Δ μ)
    (hf : Function.Injective f) (hq : Function.Surjective q) (hex : Function.Exact f q) :
    ∃ s : Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] E,
      q.comp s = LinearMap.id := by
  let := Verma.lieRingModule H Δ μ
  let := Verma.lieModule H Δ μ
  apply hE.verma_surjection_splits_of_kernel_weights H Δ μ q hq
  intro i v hv0 hv
  obtain ⟨w,hw⟩ := (hex v).mp hv0
  have hweight : w ∈ weightSpace (Verma.Space H Δ μ)
      (μ + (generatorBasis H Δ).baseSupp i) := by
    apply (mem_weightSpace _ _).mpr
    intro h
    apply hf
    change f (UniversalEnvelopingAlgebra.ι K (h:L) • w) = f (_ • w)
    have hfs := (f.restrictScalars K).map_smul ((μ + (generatorBasis H Δ).baseSupp i) h) w
    change f (_ • w) = _ • f w at hfs
    rw [map_smul, hfs, hw, hv]
  by_cases hw0 : w = 0
  · simpa [hw0] using hw.symm
  have hle := Verma.weight_le_highest H Δ μ hweight hw0
  rw [generatorBasis_baseSupp] at hle
  have heq := weightLE_antisymm Δ.linearIndepOn_root
    (weightLE_add_simpleRoot (k:=K) (fun j : Δ.support => (rootSystem H).root j) μ i) hle
  have hz : (rootSystem H).root i = 0 :=
    add_left_cancel (heq.symm.trans (add_zero μ).symm)
  have hLI : LinearIndependent K (fun j : Δ.support => (rootSystem H).root j) :=
    Δ.linearIndepOn_root
  exact (hLI.ne_zero i hz).elim

/-- The general weight-order splitting statement for a highest-weight kernel,
expressed with actual surjections from Verma and an actual short exact sequence. -/
theorem IsInCategoryO.verma_extension_splits_of_not_lt
    {C : Type*} [AddCommGroup C] [Module K C]
    [Module (UniversalEnvelopingAlgebra K L) C]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) C]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K C]
    (hE : IsInCategoryO K L H (nPos H Δ) E) (μ ν : H →ₗ[K] K)
    (r : Verma.Space H Δ ν →ₗ[UniversalEnvelopingAlgebra K L] C) (hr : Function.Surjective r)
    (hnot : ¬ (WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) μ ν ∧ μ ≠ ν))
    (f : C →ₗ[UniversalEnvelopingAlgebra K L] E)
    (q : E →ₗ[UniversalEnvelopingAlgebra K L] Verma.Space H Δ μ)
    (hf : Function.Injective f) (hq : Function.Surjective q) (hex : Function.Exact f q) :
    ∃ s : Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] E,
      q.comp s = LinearMap.id := by
  apply hE.verma_surjection_splits_of_kernel_weights H Δ μ q hq
  intro i v hv0 hv
  obtain ⟨w,hw⟩ := (hex v).mp hv0
  by_cases hw0 : w = 0
  · simpa [hw0] using hw.symm
  have hweight : ∀ h : H, UniversalEnvelopingAlgebra.ι K (h:L) • w =
      (μ + (generatorBasis H Δ).baseSupp i) h • w := by
    intro h
    apply hf
    have hfs := (f.restrictScalars K).map_smul ((μ + (generatorBasis H Δ).baseSupp i) h) w
    change f (_ • w) = _ • f w at hfs
    rw [map_smul, hfs, hw, hv]
  have hle := Verma.weight_le_highest_of_surjective H Δ ν r hr hweight hw0
  rw [generatorBasis_baseSupp] at hle
  have hstep := weightLE_add_simpleRoot (k:=K)
    (fun j : Δ.support => (rootSystem H).root j) μ i
  have hne : μ ≠ ν := by
    intro he
    subst ν
    have heq := weightLE_antisymm Δ.linearIndepOn_root hstep hle
    have hz : (rootSystem H).root i = 0 :=
      add_left_cancel (heq.symm.trans (add_zero μ).symm)
    have hLI : LinearIndependent K (fun j : Δ.support => (rootSystem H).root j) := Δ.linearIndepOn_root
    exact hLI.ne_zero i hz
  exact (hnot ⟨weightLE_trans hstep hle, hne⟩).elim

/-- The short-exact-sequence form of Humphreys 3.1(b). -/
theorem IsInCategoryO.verma_simple_extension_splits_of_le
    (hE : IsInCategoryO K L H (nPos H Δ) E) (μ ν : H →ₗ[K] K)
    (hle : WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) ν μ)
    (f : Verma.SimpleQuotient H Δ ν →ₗ[UniversalEnvelopingAlgebra K L] E)
    (q : E →ₗ[UniversalEnvelopingAlgebra K L] Verma.Space H Δ μ)
    (hf : Function.Injective f) (hq : Function.Surjective q) (hex : Function.Exact f q) :
    ∃ s : Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] E,
      q.comp s = LinearMap.id := by
  apply hE.verma_extension_splits_of_not_lt H Δ μ ν
    (Verma.maximalSubmodule H Δ ν).mkQ
    (Verma.maximalSubmodule H Δ ν).mkQ_surjective ?_ f q hf hq hex
  rintro ⟨hup, hne⟩
  exact hne (weightLE_antisymm Δ.linearIndepOn_root hup hle)

end BGG
