import BGG.Center.CentralizerProjection
import BGG.Center.TransposeProjection

/-! The two ideals of §1.7 coincide after intersection with the Cartan
centralizer. Each coset has a unique Cartan representative. -/
set_option Elab.async false
noncomputable section
namespace BGG.Center.CartanCentralizer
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

open BGG.PBW BGG.Verma
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "UB" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "UH" => UniversalEnvelopingAlgebra K H
local notation "W" => PBW.OrderedWord (finrank K (nNeg H Δ))
local notation "N" => envelopingMap (LieSubalgebra.incl (nNeg H Δ))
local notation "B" => envelopingMap (LieSubalgebra.incl (bPos H Δ))
local notation "I" => envelopingMap (LieSubalgebra.incl H)
local notation "b" => orderedMonomialBasis (negativeRootBasis H Δ)
local notation "π" => harishChandraProjection H Δ
local notation "c" => vermaCoefficientPolynomial H Δ
local notation "ι" => UniversalEnvelopingAlgebra.ι K

local notation "L₊" => positiveRelationIdeal H Δ

open MulOpposite
variable [IsAlgClosed K]
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "tr" => transposeLinearMap (Chevalley.rootAntiInvolution H Δ)

def negativeRightIdeal : Submodule (U)ᵐᵒᵖ U :=
  Submodule.span (U)ᵐᵒᵖ (Set.range fun x : nNeg H Δ => ι (x:L))

local notation "L₋" => negativeRightIdeal H Δ

theorem transpose_mul (x y : U) : tr (x*y) = tr y * tr x := by
  rw [transposeLinearMap_apply,map_mul,unop_mul]
  rfl

theorem transpose_twice (x : U) : tr (tr x) = x := (τ).enveloping_involutive x

theorem transpose_positive {x : U} (hx : x ∈ L₊) : tr x ∈ L₋ := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z,rfl⟩ := hy
    rw [transposeLinearMap_apply,LieAntiInvolution.envelopingHom_ι,unop_op]
    exact Submodule.subset_span ⟨⟨_,Chevalley.rootAntiInvolution_mem_nNeg H Δ z.property⟩,rfl⟩
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add];exact Submodule.add_mem _ ha hb
  | smul a z _ hz =>
    change tr (a*z) ∈ L₋
    rw [transpose_mul]
    exact (L₋).smul_mem (op (tr a)) hz

theorem transpose_negative {x : U} (hx : x ∈ L₋) : tr x ∈ L₊ := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z,rfl⟩ := hy
    rw [transposeLinearMap_apply,LieAntiInvolution.envelopingHom_ι,unop_op]
    exact positive_iota_mem_relationIdeal H Δ ⟨_,Chevalley.rootAntiInvolution_mem_nPos H Δ z.property⟩
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add];exact Submodule.add_mem _ ha hb
  | smul a z _ hz =>
    change tr (z*unop a) ∈ L₊
    rw [transpose_mul]
    exact (L₊).smul_mem (tr (unop a)) hz

theorem transpose_mem (z : zeroPart H) : tr z.val ∈ zeroPart H := by
  apply (mem_zeroPart_iff H _).mpr
  intro h
  have he := congrArg (tr) ((mem_zeroPart_iff H _).mp z.property h)
  have ht : tr (ι (h:L)) = ι (h:L) := by
    rw [transposeLinearMap_apply,LieAntiInvolution.envelopingHom_ι,unop_op,
      Chevalley.rootAntiInvolution_cartan]
  rw [Ring.lie_def,map_sub,transpose_mul,transpose_mul,ht,map_zero,sub_eq_zero] at he
  exact sub_eq_zero.mpr he.symm

theorem kernel_negative_iff (z : zeroPart H) :
    z ∈ RingHom.ker (projection H Δ) ↔ z.val ∈ L₋ := by
  let u : zeroPart H := ⟨_,transpose_mem H Δ z⟩
  have hu : projection H Δ u = projection H Δ z := harishChandraProjection_rootTranspose H Δ z.val
  rw [RingHom.mem_ker,← hu,← RingHom.mem_ker,kernel_iff]
  change tr z.val ∈ L₊ ↔ _
  exact ⟨fun he => (transpose_twice H Δ z.val) ▸ transpose_positive H Δ he,transpose_negative H Δ⟩

theorem intersections_equal (z : zeroPart H) :
    z.val ∈ L₊ ↔ z.val ∈ L₋ :=
  (kernel_iff H Δ z).symm.trans (kernel_negative_iff H Δ z)

omit [IsAlgClosed K] in
theorem cartan_decomposition (z : zeroPart H) :
    ∃! a : UH, z.val - I a ∈ L₊ := by
  refine ⟨π z.val,cartan_remainder H Δ z,?_⟩
  intro a ha
  have he := positiveRelationIdeal_projection_zero H Δ ha 1
  rw [one_mul,map_sub,harishChandraProjection_cartan,sub_eq_zero] at he
  exact he.symm

end BGG.Center.CartanCentralizer
