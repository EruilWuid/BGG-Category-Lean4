import BGG.Verma.ShapovalovElement
import BGG.Verma.RootPartitionIndex
import BGG.Verma.ShapovalovMatrix

/-! Converting the prescribed leading product of simple generators in §4.12
to a PBW word. The root basis need not have the Chevalley normalization. -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma
open BGG.PBW LieAlgebra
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
attribute [local instance] lieRingModule lieModule
local notation "N" => finrank K (nNeg H Δ)
local notation "I" => Fin (N)
local notation "W" => OrderedWord (N)
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "UB" => UniversalEnvelopingAlgebra K (bNeg H Δ)
local notation "P" => MvPolynomial Δ.support K
local notation "G" => generatorBasis H Δ
local notation "b" => negativeRootBasis H Δ
local notation "B" => orderedMonomialBasis (b)
local notation "F" => wordFiltration (b)
local notation "Y" => Center.negativeSimple H Δ
local notation "j₋" => envelopingMap (LieSubalgebra.incl (nNeg H Δ))
local notation "jᵦ" => envelopingMap (LieSubalgebra.incl (bNeg H Δ))


theorem simple_lower_is_scaled_letter (i : Δ.support) :
    ∃ (j : I) (c : K), c ≠ 0 ∧ negativeRootWeight H Δ j = -(G).baseSupp i ∧
      Y i = c • b j := by
  let j := (negativeBasisPositiveEquiv H Δ).symm ⟨i,Δ.isPos_of_mem_support i.property⟩
  have hj : negativeRootWeight H Δ j = -(G).baseSupp i := by
    rw [negativeRootWeight_positive_index,generatorBasis_baseSupp]
    unfold j
    rw [Equiv.apply_symm_apply]
  let a := (rootBasisIndexEquiv H Δ).symm j
  have hf : (G).f i ∈ rootSpace H (negativeWeight H Δ a) := by
    apply LieModule.weightSpace_le_genWeightSpace
    refine (LieModule.mem_weightSpace _ _).mpr fun h => ?_
    change ⁅(h:L),(G).f i⁆ = negativeRootWeight H Δ j h • (G).f i
    rw [hj,LinearMap.neg_apply,neg_smul,(G).baseSupp_apply_smul_f,neg_neg]
    rfl
  have hspan : (rootSpace H (negativeWeight H Δ a)).toSubmodule =
      K ∙ negativeRootVector H Δ a :=
    toSubmodule_rootSpace_eq_span a.val.val (H.isNonZero_coe_root a.val) _
      (negativeRootVector_ne_zero H Δ a) (negativeRootVector_mem H Δ a)
  have hm : (G).f i ∈ K ∙ negativeRootVector H Δ a := by rw [← hspan]; exact hf
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨j,c,?_,hj,?_⟩
  · intro hz
    exact ((G).sl2 i).f_ne_zero (by rw [← hc,hz,zero_smul])
  · apply Subtype.ext
    have he : (b j : L) = negativeRootVector H Δ a := by
      simp only [negativeRootBasis,Basis.reindex_apply,rootBasis_coe,a]
    change (G).f i = c • (b j : L)
    rw [he,hc]

theorem simple_product_scaled_word (v : List Δ.support) :
    ∃ (w : List (I)) (c : K), c ≠ 0 ∧ w.length = v.length ∧
      negativeWordWeight H Δ w = -(v.map (G).baseSupp).sum ∧
      generatorWord (v.map (Y)) = c • word (b) w := by
  induction v with
  | nil => exact ⟨[],1,one_ne_zero,rfl,by simp [negativeWordWeight],by simp [generatorWord]⟩
  | cons i v ih =>
    obtain ⟨j,d,hd,hj,he⟩ := simple_lower_is_scaled_letter H Δ i
    obtain ⟨w,c,hc,hl,hw,hw'⟩ := ih
    refine ⟨j::w,d*c,mul_ne_zero hd hc,by rw [List.length_cons,List.length_cons,hl],?_,?_⟩
    · change (List.map (negativeRootWeight H Δ) (j::w)).sum = _
      rw [List.map_cons,List.sum_cons,hj]
      unfold negativeWordWeight at hw
      rw [hw,List.map_cons,List.sum_cons,neg_add]
    · rw [List.map_cons,he,word_cons]
      change UniversalEnvelopingAlgebra.ι K (d • b j) * generatorWord (v.map (Y)) = _
      rw [map_smul,hw',smul_mul_assoc,mul_smul_comm,smul_smul]

end BGG.Verma
