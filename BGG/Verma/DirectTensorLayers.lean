import BGG.Verma.DirectTensorSteps
import BGG.CategoryO.VermaFlagCharacterTest
import BGG.CategoryO.HighestWeight

/-! The consecutive quotients in the direct tensor filtration of §3.6. -/
set_option Elab.async false
noncomputable section
namespace BGG.DirectVermaFlag
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
variable {E : Type*} [AddCommGroup E] [Module K E]
    [Module (UniversalEnvelopingAlgebra K L) E]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]
local notation "Idx" => Fin (finrank K E)
local notation "ι" => UniversalEnvelopingAlgebra.ι K
open scoped TensorProduct
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
variable (lam : H →ₗ[K] K)
local notation "V" => Verma.Space H Δ lam
local notation "v₀" => Verma.generator H Δ lam
local notation "T" => E ⊗[K] (V)
attribute [local instance] diagModule diagTower diagComm
variable (b : Ordered H Δ E)
local notation "A" => step H Δ lam b
local notation "t" => seed H Δ lam b
local notation "Q" => Layer (A)
variable (i : Fin (finrank K E))

def predecessor : Submodule U (A (i.val+1)) := (A i.val).comap (A (i.val+1)).subtype

def liftedSeed : A (i.val+1) := ⟨t i, seed_mem H Δ lam b (Nat.lt_succ_self _)⟩

def layerSeed : Q i.val := (predecessor H Δ lam b i).mkQ (liftedSeed H Δ lam b i)

theorem raising_seed (a : Δ.support) :
    ι ((generatorBasis H Δ).e a) • t i ∈ A i.val := by
  let x := (generatorBasis H Δ).e a
  have hx : x ∈ nPos H Δ := LieSubalgebra.subset_lieSpan (Set.mem_range_self a)
  have hv : ι x • (v₀) = 0 :=
    HighestWeightQuotient.positive_generator H (nPos H Δ) lam ⟨x,hx⟩
  change ι x • (b.vec i ⊗ₜ[K] (v₀)) ∈ A i.val
  rw [tensorEnvelopingModule_iota_tmul,hv,TensorProduct.tmul_zero,add_zero]
  exact tensor_mem_of_span H Δ lam b (b.raising H Δ i a)

theorem seed_weight (h : H) :
    ι (h : L) • t i = (lam + b.wt i) h • t i := by
  unfold seed
  rw [tensorEnvelopingModule_iota_tmul,b.eigen,
    show ι (h : L) • (v₀) = lam h • (v₀) from
      HighestWeightQuotient.cartan_generator H (nPos H Δ) lam h,
    ← TensorProduct.smul_tmul',TensorProduct.tmul_smul,← add_smul,LinearMap.add_apply,add_comm]

/-- The image of the new tensor is highest, allowing the zero image at this step. -/
theorem layer_highest :
    HighestWeightQuotient.IsHighestWeight H (nPos H Δ) (lam + b.wt i)
      (layerSeed H Δ lam b i) := by
  let LQ := Q i.val
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=LQ)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=LQ)
  constructor
  · intro x
    refine lie_eq_zero_of_mem_lieSpan_generators (M := LQ) (generatorBasis H Δ).e
      (layerSeed H Δ lam b i) ?_ x.property
    intro a
    let J := predecessor H Δ lam b i
    change ι ((generatorBasis H Δ).e a) • J.mkQ (liftedSeed H Δ lam b i) = 0
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero J).mpr (raising_seed H Δ lam b i a)
  · intro h
    let J := predecessor H Δ lam b i
    let y := liftedSeed H Δ lam b i
    change ι (h : L) • J.mkQ y = _ • J.mkQ y
    rw [← map_smul, show ι (h : L) • y = (lam + b.wt i) h • y from
      Subtype.ext (seed_weight H Δ lam b i h)]
    exact (J.mkQ.restrictScalars K).map_smul _ _

def layerMap : Verma.Space H Δ (lam + b.wt i) →ₗ[U] Q i.val :=
  HighestWeightQuotient.lift H (nPos H Δ) _ (layer_highest H Δ lam b i)

theorem layerMap_generator :
    layerMap H Δ lam b i (Verma.generator H Δ (lam+b.wt i)) = layerSeed H Δ lam b i :=
  HighestWeightQuotient.lift_generator _ _ _ _

/-- The preimage of the range contains every earlier seed and the new one. -/
theorem layerMap_surjective : Function.Surjective (layerMap H Δ lam b i) := by
  let J := predecessor H Δ lam b i
  let R := (layerMap H Δ lam b i).range
  let Y := R.comap J.mkQ
  let s := (A (i.val+1)).subtype
  have htop : A (i.val+1) ≤ Y.map s := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change j.val < i.val+1 at hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
    · let y : A (i.val+1) := ⟨t j,seed_mem H Δ lam b hj⟩
      have hy : y ∈ J := seed_mem H Δ lam b h
      have hz : J.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero J).mpr hy
      exact ⟨y,show J.mkQ y ∈ R by rw [hz]; exact R.zero_mem,rfl⟩
    · have he : j = i := Fin.ext h
      subst j
      exact ⟨liftedSeed H Δ lam b i,⟨_,layerMap_generator H Δ lam b i⟩,rfl⟩
  intro z
  obtain ⟨x,rfl⟩ := J.mkQ_surjective z
  obtain ⟨y,hy,he⟩ := htop x.property
  have hxy : y = x := Subtype.ext he
  subst y
  exact hy

end BGG.DirectVermaFlag
