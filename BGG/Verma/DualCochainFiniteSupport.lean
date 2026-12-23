import BGG.Verma.DualCochainSelection

/-! A restricted-dual cochain is recovered from finitely many selected full-dual components. -/

noncomputable section

namespace BGG.Verma.DualCochainFiniteSupport

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CEAugmentation CEFreeCochains CEFreeSignedComparison WeightHomogeneous
open DualCochainCoefficients DualCochainSelection
open scoped ModuleCat.Algebra TensorProduct Classical BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Verma.lieRingModule Verma.lieModule
attribute [local instance] DualCochainCoefficients.transposeRing DualCochainCoefficients.transposeLie
  DualCochainCoefficients.fullPositive DualCochainCoefficients.restrictedPositive
  DualCochainCoefficients.fullPositiveTower DualCochainCoefficients.restrictedPositiveTower
  DualCochainCoefficients.fullPositiveComm DualCochainCoefficients.restrictedPositiveComm
attribute [local instance] CENegativeCartan.envelopingLieRing CENegativeCartan.envelopingLieModule
  CENegativeCartan.nilradicalLieRing CENegativeCartan.nilradicalLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

local notation "U₊" => UniversalEnvelopingAlgebra K (nPos H Δ)
local notation "U₋" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "A" n => (U₊ ⊗[K] (⋀[K]^n (nPos H Δ)))
local notation "B" n => (U₋ ⊗[K] (⋀[K]^n (nNeg H Δ)))
local notation "V" => Verma.Space H Δ μ
local notation "D" => Module.Dual K V
local notation "Q" => Restricted H Δ μ
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "π" => DualCochainCoefficients.projection H Δ μ
local notation "hQ" => LieAntiInvolution.weightDual_weightSemisimple (M := V)
  (Chevalley.rootAntiInvolution H Δ) H (adjoint_weightSemisimple H)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

/-- On the restricted dual, the full-dual projection is its ordinary weight component. -/
theorem projection_on_restricted (χ : H →ₗ[K] K) (f : Q) :
    (π) (-χ) f.val = (weightProjection (hQ) χ f : Q) := by
  let q := (π) (-χ)
  let i := (Q).incl.toLinearMap
  have he : q.comp i = WeightHomogeneous.projection (hQ) χ := by
    apply linearMap_ext_weight (hQ)
    intro ψ z
    have hz : z.val.val ∈ LieModule.weightSpace D ψ :=
      map_weightSpace_le ((Q).incl.restrictLie H) ψ (LieSubmodule.mem_map_of_mem z.property)
    by_cases h : ψ=χ
    · subst ψ
      change (π) (-χ) z.val.val = (weightProjection (hQ) χ z.val : Q)
      rw [weightProjection_same]
      apply Subtype.ext
      unfold DualCochainCoefficients.projection
      rw [neg_neg]
      exact (τ).restrictedProjection_of_weight H (Chevalley.rootAntiInvolution_cartan H Δ)
        (Verma.weightSemisimple H Δ μ) (adjoint_weightSemisimple H) χ z.val.val hz
    · change (π) (-χ) z.val.val = (weightProjection (hQ) χ z.val : Q)
      rw [weightProjection_ne (hQ) χ ψ h z]
      apply Subtype.ext
      apply LinearMap.ext
      intro a
      unfold DualCochainCoefficients.projection
      rw [neg_neg,LieAntiInvolution.restrictedProjection_apply]
      exact (τ).dual_weight_vanishes H (Chevalley.rootAntiInvolution_cartan H Δ) ψ χ h z.val.val _
        (weightProjection (Verma.weightSemisimple H Δ μ) χ a).property hz
  exact LinearMap.congr_fun he f

/-- A finite set containing the weight support recovers a restricted functional by summing projections. -/
theorem sum_projection (f : Q) (S : Finset (H →ₗ[K] K))
    (hS : (weightDecompositionEquiv (hQ) f).support ⊆ S) :
    (∑ χ ∈ S, (π) (-χ) f.val) = f := by
  let d := weightDecompositionEquiv (hQ) f
  calc
    _ = ∑ χ ∈ S, (d χ : Q) := by
      apply Finset.sum_congr rfl
      intro χ _
      exact projection_on_restricted H Δ μ χ f
    _ = ∑ χ ∈ d.support, (d χ : Q) := by
      symm
      apply Finset.sum_subset hS
      intro χ _ hχ
      rw [DFinsupp.notMem_support_iff.mp hχ]
      rfl
    _ = f := by
      have he := (weightDecompositionEquiv (hQ)).symm_apply_apply f
      change DirectSum.coeLinearMap (fun χ : H →ₗ[K] K => (LieModule.weightSpace Q χ).toSubmodule) d = f at he
      rw [DirectSum.coeLinearMap_eq_dfinsuppSum] at he
      exact he

/-- The weight of a vector in the wedge basis is the sum of its chosen negative roots. -/
def exteriorBasisWeight (n : ℕ)
    (i : Set.powersetCard (Fin (Module.finrank K (nNeg H Δ))) n) : H →ₗ[K] K :=
  ∑ j : Fin n, negativeRootWeight H Δ (Set.powersetCard.ofFinEmbEquiv.symm i j)

/-- The corresponding free generator has the same weight as its exterior basis vector. -/
theorem negativeGenerator_weight (n : ℕ)
    (i : Set.powersetCard (Fin (Module.finrank K (nNeg H Δ))) n) :
    (1 : U₋) ⊗ₜ[K] ((negativeRootBasis H Δ).exteriorPower n) i ∈
      LieModule.weightSpace (B n) (exteriorBasisWeight H Δ n i) := by
  have hone : (1 : U₋) ∈ LieModule.weightSpace U₋ (0 : H →ₗ[K] K) := by
    rw [LieModule.mem_weightSpace]
    intro h
    change Enveloping.NegativeCartan.operator H Δ h (1 : U₋) = 0 • (1 : U₋)
    rw [Enveloping.NegativeCartan.operator_one,zero_smul]
  have hω : ((negativeRootBasis H Δ).exteriorPower n) i ∈
      LieModule.weightSpace (⋀[K]^n (nNeg H Δ)) (exteriorBasisWeight H Δ n i) := by
    rw [LieModule.mem_weightSpace]
    intro h
    let b := negativeRootBasis H Δ
    have hb (j) : ⁅h,b j⁆ = negativeRootWeight H Δ j h • b j :=
      Subtype.ext (lie_negativeRootBasis H Δ h j)
    simpa only [exteriorBasisWeight,LinearMap.sum_apply] using
      ExteriorPowerAction.lie_exteriorBasis b n h (fun j => negativeRootWeight H Δ j h) hb i
  simpa only [zero_add] using
    tmul_mem_weightSpace (0 : H →ₗ[K] K) (exteriorBasisWeight H Δ n i) hone hω

/-- The cochain has a finite set of component degrees whose selection recovers it. -/
theorem exists_sum_selected (n : ℕ) (f : (A n) →ₗ[U₊] Q) :
    ∃ S : Finset (H →ₗ[K] K),
      (∑ α ∈ S, selected H Δ μ n α ((inclusion H Δ μ).comp f)) = f := by
  let b := (negativeRootBasis H Δ).exteriorPower n
  let c := b.map (exteriorEquiv H Δ n).symm
  let z i : A n := (1 : U₊) ⊗ₜ[K] (c i)
  let Δi := exteriorBasisWeight H Δ n
  let Sh i := ((weightDecompositionEquiv (hQ) (f (z i))).support).image (fun χ => -χ-Δi i)
  let S := Finset.univ.biUnion Sh
  refine ⟨S,?_⟩
  apply (cochainEquiv (K := K) (L := nPos H Δ) (M := Q) n).injective
  apply c.ext
  intro i
  let e : Equiv.Perm (H →ₗ[K] K) :=
    { toFun := fun α => -(α+Δi i)
      invFun := fun χ => -χ-Δi i
      left_inv := by
        intro α
        change -(-(α+Δi i))-Δi i = α
        rw [neg_neg,add_sub_cancel_right]
      right_inv := by
        intro χ
        change -((-χ-Δi i)+Δi i) = χ
        rw [sub_add_cancel,neg_neg] }
  let a : B n := (1 : U₋) ⊗ₜ[K] b i
  have ha : termEquiv H Δ n (z i) = a := by
    change termEquiv H Δ n ((1 : U₊) ⊗ₜ[K] (exteriorEquiv H Δ n).symm (b i)) = _
    rw [termEquiv,TensorProduct.congr_tmul,LinearEquiv.apply_symm_apply]
    change Chevalley.signedEnvelopingEquiv H Δ (1 : U₊) ⊗ₜ[K] b i = a
    rw [map_one]
  have hb : a ∈ LieModule.weightSpace (B n) (Δi i) :=
    negativeGenerator_weight H Δ n i
  have hS : (weightDecompositionEquiv (hQ) (f (z i))).support ⊆ S.map e.toEmbedding := by
    intro χ hχ
    have ht : -χ-Δi i ∈ S :=
      Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨χ,hχ,rfl⟩⟩
    have he : e (-χ-Δi i) = χ := by
      change -((-χ-Δi i)+Δi i) = χ
      abel
    rw [← he]
    exact Finset.mem_map_of_mem _ ht
  change (∑ α ∈ S, selected H Δ μ n α ((inclusion H Δ μ).comp f)) (z i) = f (z i)
  rw [LinearMap.sum_apply]
  calc
    _ = ∑ α ∈ S, (π) (α+Δi i) (f (z i)).val := by
      apply Finset.sum_congr rfl
      intro α _
      rw [selected_apply,ha]
      let y : LieModule.weightSpace (B n) (Δi i) := ⟨a,hb⟩
      change select _ (π) α _ y.val = _
      rw [select_apply_weight]
      change (π) (α+Δi i) ((f ((termEquiv H Δ n).symm a)).val) = _
      rw [← ha,LinearEquiv.symm_apply_apply]
    _ = ∑ χ ∈ S.map e.toEmbedding, (π) (-χ) (f (z i)).val := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro α _
      change (π) (α+Δi i) (f (z i)).val = (π) (-(-(α+Δi i))) (f (z i)).val
      rw [neg_neg]
    _ = f (z i) := sum_projection H Δ μ (f (z i)) _ hS

end BGG.Verma.DualCochainFiniteSupport