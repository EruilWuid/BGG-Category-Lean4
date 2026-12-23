import BGG.Enveloping.ContravariantForm
import BGG.Verma.Irreducible

/-! Contravariant uniqueness on actual Verma modules and all their quotients. -/
noncomputable section
namespace BGG.Verma
open MulOpposite BGG.Lie.RootTriangular Module LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)
  (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
attribute [local instance] lieRingModule lieModule
include hτ

/-- On the PBW weight basis, the highest-vector functional is fixed by its top value. -/
theorem contravariant_generator_ext
    (B C : LinearMap.BilinForm K (Space H Δ μ))
    (hB : IsContravariant τ B) (hC : IsContravariant τ C)
    (htop : B (generator H Δ μ) (generator H Δ μ) =
      C (generator H Δ μ) (generator H Δ μ)) :
    B (generator H Δ μ) = C (generator H Δ μ) := by
  apply (monomialBasis H Δ μ).ext
  intro w
  by_cases he : monomialWeight H Δ μ w = μ
  · rw [(monomialWeight_eq_highest_iff H Δ μ w).mp he, monomialBasis_empty]
    exact htop
  · have hv : generator H Δ μ ∈ LieModule.weightSpace (Space H Δ μ) μ := by
      rw [LieModule.mem_weightSpace]
      exact HighestWeightQuotient.cartan_generator H (nPos H Δ) μ
    have hw : monomialBasis H Δ μ w ∈
        LieModule.weightSpace (Space H Δ μ) (monomialWeight H Δ μ w) :=
      (LieModule.mem_weightSpace _ _).mpr (monomialBasis_weight H Δ μ w)
    exact (hB.weight_orthogonal H hτ _ _ (Ne.symm he) _ _ hv hw).trans
      (hC.weight_orthogonal H hτ _ _ (Ne.symm he) _ _ hv hw).symm

/-- Humphreys 3.14(b): a contravariant bilinear form is determined by the top pairing.
Symmetry is not needed for this uniqueness assertion. -/
theorem contravariant_ext
    (B C : LinearMap.BilinForm K (Space H Δ μ))
    (hB : IsContravariant τ B) (hC : IsContravariant τ C)
    (htop : B (generator H Δ μ) (generator H Δ μ) =
      C (generator H Δ μ) (generator H Δ μ)) : B = C := by
  have hg := contravariant_generator_ext H Δ μ τ hτ B C hB hC htop
  apply LinearMap.BilinForm.ext
  intro v w
  have hv : v ∈ Submodule.span (UniversalEnvelopingAlgebra K L) {generator H Δ μ} := by
    rw [HighestWeightQuotient.cyclic]
    trivial
  obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [hB u, hC u, hg]

variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]

omit hτ in
/-- Pullback along an actual enveloping-module map preserves contravariance. -/
theorem contravariant_pullback
    (f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] M)
    (B : LinearMap.BilinForm K M) (hB : IsContravariant τ B) :
    IsContravariant τ (B.compl₁₂ (f.restrictScalars K) (f.restrictScalars K)) := by
  intro u v w
  change B (f (u • v)) (f w) = B (f v) (f (unop (τ.envelopingHom u) • w))
  rw [f.map_smul, f.map_smul, hB]

/-- Every quotient of the actual Verma module has the same top-pairing uniqueness. -/
theorem quotient_contravariant_ext
    (f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] M) (hf : Function.Surjective f)
    (B C : LinearMap.BilinForm K M) (hB : IsContravariant τ B) (hC : IsContravariant τ C)
    (htop : B (f (generator H Δ μ)) (f (generator H Δ μ)) =
      C (f (generator H Δ μ)) (f (generator H Δ μ))) : B = C := by
  have he := contravariant_ext H Δ μ τ hτ
    (B.compl₁₂ (f.restrictScalars K) (f.restrictScalars K))
    (C.compl₁₂ (f.restrictScalars K) (f.restrictScalars K))
    (contravariant_pullback H Δ μ τ f B hB)
    (contravariant_pullback H Δ μ τ f C hC) htop
  apply LinearMap.BilinForm.ext
  intro v w
  obtain ⟨v', rfl⟩ := hf v
  obtain ⟨w', rfl⟩ := hf w
  exact LinearMap.congr_fun (LinearMap.congr_fun he v') w'

/-- Relative to a form with nonzero top value, every contravariant form is a scalar multiple. -/
theorem quotient_contravariant_eq_smul
    (f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] M) (hf : Function.Surjective f)
    (B C : LinearMap.BilinForm K M) (hB : IsContravariant τ B) (hC : IsContravariant τ C)
    (hCtop : C (f (generator H Δ μ)) (f (generator H Δ μ)) ≠ 0) :
    B = (B (f (generator H Δ μ)) (f (generator H Δ μ)) /
      C (f (generator H Δ μ)) (f (generator H Δ μ))) • C := by
  apply quotient_contravariant_ext H Δ μ τ hτ f hf B _ hB
  · intro u v w
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [hC]
  · simp only [LinearMap.smul_apply, smul_eq_mul]
    exact (div_mul_cancel₀ _ hCtop).symm

/-- In particular two normalized contravariant forms on a highest-weight quotient coincide. -/
theorem quotient_normalized_contravariant_unique
    (f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] M) (hf : Function.Surjective f)
    (B C : LinearMap.BilinForm K M) (hB : IsContravariant τ B) (hC : IsContravariant τ C)
    (hBtop : B (f (generator H Δ μ)) (f (generator H Δ μ)) = 1)
    (hCtop : C (f (generator H Δ μ)) (f (generator H Δ μ)) = 1) : B = C :=
  quotient_contravariant_ext H Δ μ τ hτ f hf B C hB hC (hBtop.trans hCtop.symm)




/-- The highest-vector functional kills the sum of all nonhighest weight spaces. -/
theorem contravariant_otherWeights_le_ker
    (B : LinearMap.BilinForm K (Space H Δ μ)) (hB : IsContravariant τ B) :
    CyclicWeight.otherWeights (M := Space H Δ μ) μ ≤ (B (generator H Δ μ)).ker := by
  apply iSup_le
  intro χ
  apply iSup_le
  intro hχ w hw
  change B (generator H Δ μ) w = 0
  have hv : generator H Δ μ ∈ LieModule.weightSpace (Space H Δ μ) μ := by
    rw [LieModule.mem_weightSpace]
    exact HighestWeightQuotient.cartan_generator H (nPos H Δ) μ
  exact hB.weight_orthogonal H hτ μ χ (Ne.symm hχ) _ _ hv hw

/-- Every proper Verma submodule is contained in the radical of every symmetric
contravariant form; normalization is not required for this inclusion. -/
theorem proper_le_contravariant_radical
    (B : ContravariantForm (M := Space H Δ μ) τ)
    (Q : Submodule (UniversalEnvelopingAlgebra K L) (Space H Δ μ)) (hQ : Q ≠ ⊤) :
    Q ≤ B.contravariant.radical := by
  have hother := CyclicWeight.proper_le_otherWeights
    (HighestWeightQuotient.cyclic H (nPos H Δ) μ) μ (highestWeightSpace_eq_span H Δ μ)
    (fun Q x m hm => Q.smul_mem (UniversalEnvelopingAlgebra.ι K (x : L)) hm)
    (weightSemisimple H Δ μ) Q hQ
  intro v hv
  rw [IsContravariant.mem_radical]
  intro w
  have hw : w ∈ Submodule.span (UniversalEnvelopingAlgebra K L) {generator H Δ μ} := by
    rw [HighestWeightQuotient.cyclic]
    trivial
  obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [B.symmetric, B.contravariant]
  exact contravariant_otherWeights_le_ker H Δ μ τ hτ B.bilin B.contravariant
    (hother (Q.smul_mem (unop (τ.envelopingHom u)) hv))

/-- The radical of a normalized symmetric contravariant Verma form is exactly
its unique maximal proper submodule. This theorem does not assume existence. -/
theorem normalized_contravariant_radical_eq_maximalSubmodule
    (B : ContravariantForm (M := Space H Δ μ) τ)
    (hB : B.bilin (generator H Δ μ) (generator H Δ μ) = 1) :
    B.contravariant.radical = maximalSubmodule H Δ μ := by
  have hproper : B.contravariant.radical ≠ ⊤ := by
    intro he
    have hv : generator H Δ μ ∈ B.contravariant.radical := by rw [he]; trivial
    have hz := (B.contravariant.mem_radical _).mp hv (generator H Δ μ)
    exact one_ne_zero (hB.symm.trans hz)
  apply le_antisymm
  · exact le_sSup hproper
  · apply sSup_le
    intro Q hQ
    exact proper_le_contravariant_radical H Δ μ τ hτ B Q hQ

end BGG.Verma
