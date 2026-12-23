import BGG.Center.RootCosetMorphisms
import BGG.Enveloping.TensorAction

/-! Root-lattice support for arbitrary diagonal tensor products. No
finiteness or assumption on the central characters is needed. -/
set_option Elab.async false
noncomputable section
namespace BGG
open Module LieAlgebra.IsKilling
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M N : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]
local notation "ι" => UniversalEnvelopingAlgebra.ι K
set_option maxHeartbeats 1400000

theorem rootCosetSubmodule_of_weight {q : RootCoset H} (χ : Module.Dual K H)
    (hχ : rootCosetOf H χ = q) {m : M}
    (hm : ∀ h : H, ι (h:L) • m = χ h • m) :
    m ∈ rootCosetSubmodule H q := by
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  rw [← hχ]
  exact weightSpace_le_rootCosetWeightSpace H χ ((LieModule.mem_weightSpace χ m).mpr hm)

theorem rootCosetSubmodule_le_of_weights {q : RootCoset H} (P : Submodule K M)
    (hP : ∀ (χ : Module.Dual K H), rootCosetOf H χ = q → ∀ m : M,
      (∀ h : H, ι (h:L) • m = χ h • m) → m ∈ P) :
    (rootCosetSubmodule H q).restrictScalars K ≤ P := by
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  rw [rootCosetSubmodule_restrictScalars]
  exact iSup_le fun χ => iSup_le fun hχ m hm =>
    hP χ hχ m ((LieModule.mem_weightSpace χ m).mp hm)

attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction in
theorem rootCosetSubmodule_tensor {q r : RootCoset H}
    (hM : rootCosetSubmodule (M:=M) H q = ⊤)
    (hN : rootCosetSubmodule (M:=N) H r = ⊤) :
    letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=M) (N:=N)
    letI := tensorEnvelopingModule_isScalarTower (K:=K) (L:=L) (M:=M) (N:=N)
    letI := tensorEnvelopingModule_smulCommClass (K:=K) (L:=L) (M:=M) (N:=N)
    rootCosetSubmodule (M:=M ⊗[K] N) H (q+r) = ⊤ := by
  let := tensorEnvelopingModule (K:=K) (L:=L) (M:=M) (N:=N)
  let := tensorEnvelopingModule_isScalarTower (K:=K) (L:=L) (M:=M) (N:=N)
  let := tensorEnvelopingModule_smulCommClass (K:=K) (L:=L) (M:=M) (N:=N)
  let T := (rootCosetSubmodule (M:=M ⊗[K] N) H (q+r)).restrictScalars K
  apply top_unique
  intro t ht
  clear ht
  change t ∈ T
  induction t using TensorProduct.inductionOn with
  | add _ _ hx hy => exact T.add_mem hx hy
  | tmul m n =>
    have hm : m ∈ rootCosetSubmodule H q := by rw [hM];trivial
    have hn : n ∈ rootCosetSubmodule H r := by rw [hN];trivial
    refine rootCosetSubmodule_le_of_weights H (T.comap ((TensorProduct.mk K M N).flip n)) ?_ hm
    intro χ hχ x hx
    refine rootCosetSubmodule_le_of_weights H (T.comap (TensorProduct.mk K M N x)) ?_ hn
    intro ψ hψ y hy
    change x ⊗ₜ[K] y ∈ rootCosetSubmodule H (q+r)
    refine rootCosetSubmodule_of_weight H (χ+ψ) (by rw [map_add,hχ,hψ]) ?_
    intro h
    rw [tensorEnvelopingModule_iota_tmul,hx h,hy h,← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul,← add_smul]
    rfl

theorem rootCosetSubmodule_of_surjective {q : RootCoset H}
    (f : M →ₗ[UniversalEnvelopingAlgebra K L] N) (hf : Function.Surjective f)
    (hM : rootCosetSubmodule (M:=M) H q = ⊤) :
    rootCosetSubmodule (M:=N) H q = ⊤ := by
  have h := rootCosetSubmodule_map_le H f q
  rw [hM,Submodule.map_top,LinearMap.range_eq_top.mpr hf] at h
  exact top_unique h

end BGG
