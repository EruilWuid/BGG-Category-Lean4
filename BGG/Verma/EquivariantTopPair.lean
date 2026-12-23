import BGG.Enveloping.EquivariantPair
import BGG.Weight.MaximalImageVector
import BGG.Verma.FiniteHighestWeightSummand
import BGG.Verma.SimpleHom
import BGG.Lie.FiniteRepresentationCartan

/-! A nonzero equivariant map into a simple highest-weight module can
hit a nonzero highest vector with the second argument already fixed
to be a highest generator. -/
set_option Elab.async false
noncomputable section
namespace BGG.EquivariantPair
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open BGG.Verma LieModule
local notation "G" => generatorBasis H Δ
local notation "S" => SimpleQuotient H Δ
local notation "v" => simpleGenerator H Δ
local notation "ι" => UniversalEnvelopingAlgebra.ι K
local notation "HW" => HighestWeightQuotient.IsHighestWeight H (nPos H Δ)

variable
  {F : Type*} [AddCommGroup F] [Module K F] [Module (UniversalEnvelopingAlgebra K L) F]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) F] [SMulCommClass (UniversalEnvelopingAlgebra K L) K F]
  [Module.Finite K F]
  (a b : H →ₗ[K] K)

theorem top_pair (p : Pair K L F (S a) (S b)) (hp : ∃ y x, p.apply y x ≠ 0) :
    ∃ y, p.apply y (v a) ≠ 0 ∧ HW b (p.apply y (v a)) := by
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=F)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=F)
  let := simpleLieRingModule H Δ b
  let := simpleLieModule H Δ b
  let := simpleQuotient_isSimple H Δ a
  have hv := simpleGenerator_highest H Δ a
  have hx := IsSimpleModule.span_singleton_eq_top U (simpleGenerator_ne_zero H Δ a)
  have hn := on_cyclic p hp (v a) hx
  let f := p.apply.flip (v a)
  let α := fun i : Δ.support => (rootSystem H).root i
  let R := fun i => LieModule.toEnd K L F ((G).e i)
  have hr (i : Δ.support) (μ : Wt) (x : F) (hx' : x ∈ weightSpace F μ) :
      R i x ∈ weightSpace F (μ + α i) := by
    apply lie_mem_weightSpace_of_root H (α i) μ ((G).e i) _ hx'
    intro h
    rw [show α i = (G).baseSupp i from (generatorBasis_baseSupp H Δ i).symm,
      LieAlgebra.Basis.baseSupp_apply_smul_e]
    rfl
  obtain ⟨μ,x,hx',hw,hk⟩ := exists_maximal_image_weight (FiniteRepresentation.weightSemisimple H)
    α Δ.linearIndepOn_root R hr f hn
  have hP : HW (μ+a) (p.apply x (v a)) := by
    constructor
    · intro y
      refine lie_eq_zero_of_mem_lieSpan_generators (M:=S b) (G).e _ ?_ y.property
      intro i
      change ι ((G).e i) • p.apply x (v a) = 0
      have h₁ : p.apply (ι ((G).e i) • x) (v a) = 0 := hk i
      have h₂ : ι ((G).e i) • v a = 0 :=
        hv.1 ⟨_,LieSubalgebra.subset_lieSpan (Set.mem_range_self i)⟩
      rw [p.lie,h₁,h₂,map_zero,add_zero]
    · intro h
      have ht : ι (h:L) • x = μ h • x := (mem_weightSpace _ _).mp hw h
      rw [p.lie,ht,hv.2 h,map_smul,LinearMap.smul_apply,map_smul,LinearMap.add_apply,add_smul]
  let t := HighestWeightQuotient.lift H (nPos H Δ) (μ+a) hP
  have ht : t ≠ 0 := by
    intro hz
    have he := HighestWeightQuotient.lift_generator H (nPos H Δ) (μ+a) hP
    exact hx' (he.symm.trans (LinearMap.congr_fun hz _))
  have he := eq_of_hom_simple_ne_zero H Δ (μ+a) b t ht
  rw [he] at hP
  exact ⟨x,hx',hP⟩

end BGG.EquivariantPair
