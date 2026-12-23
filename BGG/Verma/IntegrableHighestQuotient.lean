import BGG.Verma.DominantMaximal
import BGG.Verma.Indecomposable
import BGG.Verma.IntegrableWeights

/-! A highest-weight quotient with terminating simple lowering strings is finite and simple (§1.6). -/
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K)
  {M : Type*} [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
local notation "U" => UniversalEnvelopingAlgebra K L
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

omit [IsAlgClosed K] in
/-- Termination of a simple lowering string on a highest vector forces its
length and the simple coroot coordinate, without assuming finite dimension. -/
theorem highest_lowering_string {v : M} (hv : v ≠ 0)
    (hw : HighestWeightQuotient.IsHighestWeight H (nPos H Δ) lam v) (i : Δ.support)
    (ht : ∃ r : ℕ, (UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).f i))^r • v = 0) :
    ∃ n : ℕ, lam ((generatorBasis H Δ).h' i) = (n : K) ∧ (UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).f i))^(n+1) • v = 0 := by
  let := lieRingModuleOfEnveloping (k := K) (g := L) (M := M)
  let := lieModuleOfEnveloping (k := K) (g := L) (M := M)
  let b := generatorBasis H Δ
  have hp : (b.sl2 i).HasPrimitiveVectorWith v (lam (b.h' i)) :=
    { ne_zero := hv
      lie_h := hw.2 (b.h' i)
      lie_e := hw.1 ⟨b.e i,LieSubalgebra.subset_lieSpan (Set.mem_range_self i)⟩ }
  have hz : ∃ r : ℕ, (LieModule.toEnd K L M (b.f i) ^ r) v = 0 := by
    simpa only [toEnd_pow_of_enveloping] using ht
  obtain ⟨n,hn,hs⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hp.ne_zero hz
  have h := hp.lie_e_pow_succ_toEnd_f n
  rw [hs,lie_zero,eq_comm,smul_eq_zero_iff_left hn,mul_eq_zero,sub_eq_zero] at h
  refine ⟨n,h.resolve_left (Nat.cast_add_one_ne_zero n),?_⟩
  simpa only [toEnd_pow_of_enveloping] using hs

/-- A cyclic highest-weight module with terminating lowering strings is
finite dimensional and isomorphic to its simple highest-weight quotient. -/
theorem integrable_highestWeight_equiv {v : M} (hv : v ≠ 0)
    (hw : HighestWeightQuotient.IsHighestWeight H (nPos H Δ) lam v)
    (hgen : Submodule.span U {v} = ⊤) (ht : ∀ i : Δ.support, ∃ r : ℕ, (UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).f i))^r • v = 0) :
    DominantIntegral H Δ lam ∧ Module.Finite K M ∧
      Nonempty (M ≃ₗ[U] SimpleQuotient H Δ lam) := by
  have hstr := fun i => highest_lowering_string H Δ lam hv hw i (ht i)
  have hd : DominantIntegral H Δ lam := fun i =>
    ⟨(hstr i).choose,(hstr i).choose_spec.1⟩
  let f : Space H Δ lam →ₗ[U] M := HighestWeightQuotient.lift H (nPos H Δ) lam hw
  have hfv : f (generator H Δ lam) = v := HighestWeightQuotient.lift_generator _ _ _ _
  have hf : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hgen,Submodule.span_le]
    exact Set.singleton_subset_iff.mpr ⟨_,hfv⟩
  have hk : f.ker = maximalSubmodule H Δ lam := by
    apply le_antisymm
    · apply proper_le_maximalSubmodule
      intro he
      have hzero : generator H Δ lam ∈ f.ker := he ▸ Submodule.mem_top
      exact hv (hfv.symm.trans hzero)
    · rw [DominantMaximal.maximalSubmodule_eq_lowering_spans H Δ lam hd]
      apply iSup_le
      intro i
      rw [Submodule.span_le,Set.singleton_subset_iff]
      change f ((UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).f i)) ^
        ((hd i).choose+1) • generator H Δ lam) = 0
      rw [f.map_smul,hfv]
      obtain ⟨n,hn,hz⟩ := hstr i
      have he : (hd i).choose = n := Nat.cast_injective (R := K)
        ((hd i).choose_spec.symm.trans hn)
      rw [he]
      exact hz
  let e : M ≃ₗ[U] SimpleQuotient H Δ lam :=
    (f.quotKerEquivOfSurjective hf).symm.trans (Submodule.quotEquivOfEq _ _ hk)
  let := simpleQuotient_finite_of_dominantIntegral H Δ lam hd
  exact ⟨hd,Module.Finite.of_surjective (e.symm.toLinearMap.restrictScalars K) e.symm.surjective,⟨e⟩⟩

end BGG.Verma
