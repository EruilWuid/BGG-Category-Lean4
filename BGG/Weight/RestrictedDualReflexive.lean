import BGG.Weight.RestrictedDualFunctor
import BGG.CategoryO.RestrictedDualWeights

noncomputable section
namespace BGG.LieAntiInvolution
variable {K L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]
variable (τ : LieAntiInvolution K L) (H : LieSubalgebra K L)
  (hL : WeightSemisimple K H L)

/-- Evaluation against the actual restricted dual, equivariant by involutivity. -/
def weightDualEvalFull :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    let W := τ.weightDualSubmodule (M := M) H hL
    letI := τ.dualLieRingModule (M := W)
    letI := τ.dualLieModule (M := W)
    M →ₗ⁅K,L⁆ Module.Dual K W := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  let W := τ.weightDualSubmodule (M := M) H hL
  letI := τ.dualLieRingModule (M := W)
  letI := τ.dualLieModule (M := W)
  refine { toLinearMap := W.incl.toLinearMap.dualMap.comp (Module.Dual.eval K M)
           map_lie' := ?_ }
  · intro x m
    ext φ
    change φ.val ⁅x,m⁆ = ⁅x, (show Module.Dual K W from _)⁆ φ
    rw [τ.dual_lie_apply]
    change φ.val ⁅x,m⁆ = ⁅τ.toLinearMap x,φ.val⁆ m
    rw [τ.dual_lie_apply, τ.involutive]

/-- Evaluation lands in the actual restricted double dual of a weight module. -/
def weightDualEval (hM : WeightSemisimple K H M) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    let W := τ.weightDualSubmodule (M := M) H hL
    letI := τ.dualLieRingModule (M := W)
    letI := τ.dualLieModule (M := W)
    M →ₗ⁅K,L⁆ τ.weightDualSubmodule (M := W) H hL := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  let W := τ.weightDualSubmodule (M := M) H hL
  letI := τ.dualLieRingModule (M := W)
  letI := τ.dualLieModule (M := W)
  apply LieModuleHom.codRestrict _ (τ.weightDualEvalFull (M := M) H hL)
  have hw : (⊤ : Submodule K M) ≤
      (ordinaryWeightPart (V := Module.Dual K W) H).comap
        (τ.weightDualEvalFull (M := M) H hL).toLinearMap := by
    rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr hM]
    apply iSup_le
    intro χ m hm
    apply (le_iSup (fun χ : H →ₗ[K] K => (LieModule.weightSpace (Module.Dual K W) χ).toSubmodule) χ)
    change m ∈ LieModule.weightSpace M χ at hm
    change τ.weightDualEvalFull H hL m ∈ LieModule.weightSpace (Module.Dual K W) χ
    rw [LieModule.mem_weightSpace] at hm ⊢
    intro h
    change ⁅(h : L),τ.weightDualEvalFull H hL m⁆ = _
    rw [← (τ.weightDualEvalFull H hL).map_lie]
    change τ.weightDualEvalFull H hL ⁅h,m⁆ = _
    rw [hm h, map_smul]
  exact fun m => hw (by trivial)

/-- Evaluation is linear over the enveloping algebra on the actual double dual. -/
def weightDualEvalEnveloping (hM : WeightSemisimple K H M) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    let W := τ.weightDualSubmodule (M := M) H hL
    letI := τ.dualLieRingModule (M := W)
    letI := τ.dualLieModule (M := W)
    letI := envelopingModule (LieModule.toEnd K L M)
    letI := τ.weightDualEnvelopingModule (M := W) H hL
    M →ₗ[UniversalEnvelopingAlgebra K L] τ.weightDualSubmodule (M := W) H hL := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  let W := τ.weightDualSubmodule (M := M) H hL
  letI := τ.dualLieRingModule (M := W)
  letI := τ.dualLieModule (M := W)
  exact lieHomEnvelopingMap (τ.weightDualEval H hL hM)



variable [LieRing.IsNilpotent H]

/-- Evaluation separates vectors because extensions of all weight functionals are available. -/
theorem weightDualEval_injective (hτ : ∀ h : H, τ.toLinearMap h = h)
    (hM : WeightSemisimple K H M) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    let W := τ.weightDualSubmodule (M := M) H hL
    letI := τ.dualLieRingModule (M := W)
    letI := τ.dualLieModule (M := W)
    Function.Injective (τ.weightDualEval H hL hM) := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  let W := τ.weightDualSubmodule (M := M) H hL
  letI := τ.dualLieRingModule (M := W)
  letI := τ.dualLieModule (M := W)
  change Function.Injective (τ.weightDualEval H hL hM)
  intro m n he
  apply (weightDecompositionEquiv hM).injective
  apply DFinsupp.ext
  intro χ
  apply Module.eval_apply_injective K
  ext φ
  let ψ : W := ⟨weightDualExtension hM χ φ,
    (le_iSup (fun χ : H →ₗ[K] K => (LieModule.weightSpace (Module.Dual K M) χ).toSubmodule) χ)
      (τ.weightDualExtension_mem H hτ hM χ φ)⟩
  exact congrArg (fun v => v.val ψ) he

/-- Finite weight spaces make evaluation onto the actual restricted double dual. -/
theorem weightDualEval_surjective (hτ : ∀ h : H, τ.toLinearMap h = h)
    (hM : WeightSemisimple K H M)
    [∀ χ : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace M χ)] :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    let W := τ.weightDualSubmodule (M := M) H hL
    letI := τ.dualLieRingModule (M := W)
    letI := τ.dualLieModule (M := W)
    Function.Surjective (τ.weightDualEval H hL hM) := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  let W := τ.weightDualSubmodule (M := M) H hL
  letI := τ.dualLieRingModule (M := W)
  letI := τ.dualLieModule (M := W)
  let WW := τ.weightDualSubmodule (M := W) H hL
  have hW : WeightSemisimple K H W := τ.weightDual_weightSemisimple H hL
  letI : ∀ χ : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace W χ) :=
    fun χ => τ.weightDualWeight_finite H hτ hM hL χ
  letI : ∀ χ : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace WW χ) :=
    fun χ => τ.weightDualWeight_finite H hτ hW hL χ
  let f := τ.weightDualEval H hL hM
  have hf := τ.weightDualEval_injective H hL hτ hM
  have hw (χ : H →ₗ[K] K) : Function.Surjective (weightSpaceMap (f.restrictLie H) χ) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    · intro x y h
      exact Subtype.ext (hf (congrArg Subtype.val h))
    · exact ((τ.weightDualWeight_character H hτ hW hL χ).trans
        (τ.weightDualWeight_character H hτ hM hL χ)).symm
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr (τ.weightDual_weightSemisimple (M := W) H hL)]
  apply iSup_le
  intro χ v hv
  obtain ⟨m, hm⟩ := hw χ ⟨v,hv⟩
  exact ⟨m.val, congrArg Subtype.val hm⟩

/-- Actual restricted biduality as an equivalence of enveloping-algebra modules. -/
def weightDualReflexiveEnvelopingEquiv (hτ : ∀ h : H, τ.toLinearMap h = h)
    (hM : WeightSemisimple K H M)
    [∀ χ : H →ₗ[K] K, Module.Finite K (LieModule.weightSpace M χ)] :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    let W := τ.weightDualSubmodule (M := M) H hL
    letI := τ.dualLieRingModule (M := W)
    letI := τ.dualLieModule (M := W)
    letI := envelopingModule (LieModule.toEnd K L M)
    letI := τ.weightDualEnvelopingModule (M := W) H hL
    M ≃ₗ[UniversalEnvelopingAlgebra K L] τ.weightDualSubmodule (M := W) H hL := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  let W := τ.weightDualSubmodule (M := M) H hL
  letI := τ.dualLieRingModule (M := W)
  letI := τ.dualLieModule (M := W)
  exact LinearEquiv.ofBijective (τ.weightDualEvalEnveloping H hL hM)
    ⟨τ.weightDualEval_injective H hL hτ hM, τ.weightDualEval_surjective H hL hτ hM⟩



/-- Canonical evaluation is natural for every Lie-module map. -/
theorem weightDualEval_natural (hM : WeightSemisimple K H M)
    (hN : WeightSemisimple K H N) (f : M →ₗ⁅K,L⁆ N) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    letI := τ.dualLieRingModule (M := N)
    letI := τ.dualLieModule (M := N)
    let W := τ.weightDualSubmodule (M := M) H hL
    let V := τ.weightDualSubmodule (M := N) H hL
    letI := τ.dualLieRingModule (M := W)
    letI := τ.dualLieModule (M := W)
    letI := τ.dualLieRingModule (M := V)
    letI := τ.dualLieModule (M := V)
    (τ.weightDualMap H hL (τ.weightDualMap H hL f)).comp (τ.weightDualEval H hL hM) =
      (τ.weightDualEval H hL hN).comp f := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  letI := τ.dualLieRingModule (M := N)
  letI := τ.dualLieModule (M := N)
  let W := τ.weightDualSubmodule (M := M) H hL
  let V := τ.weightDualSubmodule (M := N) H hL
  letI := τ.dualLieRingModule (M := W)
  letI := τ.dualLieModule (M := W)
  letI := τ.dualLieRingModule (M := V)
  letI := τ.dualLieModule (M := V)
  rfl
end BGG.LieAntiInvolution


