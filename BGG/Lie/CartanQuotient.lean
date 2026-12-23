import BGG.Lie.BorelQuotient
import BGG.CategoryO.RelativeBorel
import BGG.Lie.WeightBasisFiber
import Mathlib.LinearAlgebra.Basis.Prod

/-! The actual Cartan quotient and the exterior input to relative Lie algebra cochains. -/

noncomputable section

namespace BGG.Lie.CartanQuotient

open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

/-- The actual quotient of the adjoint Cartan module by the Cartan submodule. -/
abbrev Space := L ⧸ H.toLieSubmodule

/-- Its quotient map is a morphism for the adjoint Cartan action. -/
def quotientMap : L →ₗ⁅K,H⁆ Space H := LieSubmodule.Quotient.mk' H.toLieSubmodule

theorem quotientMap_cartan (h : H) : quotientMap H h.val = 0 :=
  (LieSubmodule.Quotient.mk_eq_zero H.toLieSubmodule).mpr h.property

/-- Retain the two nilradical components of the actual triangular decomposition. -/
def rootProjection : L →ₗ[K] nNeg H Δ × nPos H Δ where
  toFun x := (((triangularEquiv H Δ).symm x).1.1,((triangularEquiv H Δ).symm x).2)
  map_add' x y := by rw [map_add]; rfl
  map_smul' a x := by rw [map_smul]; rfl

theorem rootProjection_decomp (x : nNeg H Δ) (h : H) (y : nPos H Δ) :
    rootProjection H Δ (x.val+h.val+y.val) = (x,y) := by
  have he : triangularEquiv H Δ ((x,h),y) = x.val+h.val+y.val := rfl
  rw [← he]
  change (((triangularEquiv H Δ).symm (triangularEquiv H Δ ((x,h),y))).1.1,
    ((triangularEquiv H Δ).symm (triangularEquiv H Δ ((x,h),y))).2) = (x,y)
  rw [LinearEquiv.symm_apply_apply]

theorem rootProjection_cartan (h : H) : rootProjection H Δ h.val = 0 := by
  change rootProjection H Δ h.val = ((0 : nNeg H Δ),(0 : nPos H Δ))
  simpa only [ZeroMemClass.coe_zero,zero_add,add_zero] using
    rootProjection_decomp H Δ (0 : nNeg H Δ) h (0 : nPos H Δ)

/-- The quotient is identified linearly with the two root components. -/
def rootComplementEquiv : (nNeg H Δ × nPos H Δ) ≃ₗ[K] Space H := by
  let F : (nNeg H Δ × nPos H Δ) →ₗ[K] L :=
    { toFun := fun z => z.1.val+z.2.val
      map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,AddMemClass.coe_add]; abel
      map_smul' a x := by simp only [Prod.smul_fst,Prod.smul_snd,SetLike.val_smul,smul_add,RingHom.id_apply] }
  let Q := H.toLieSubmodule.toSubmodule
  let inv := Q.liftQ (rootProjection H Δ) (fun _ hx => rootProjection_cartan H Δ ⟨_,hx⟩)
  refine LinearEquiv.ofLinearMap ((quotientMap H).toLinearMap.comp F) inv ?_ ?_
  · apply LinearMap.ext
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      obtain ⟨⟨⟨a,h⟩,b⟩,rfl⟩ := (triangularEquiv H Δ).surjective z
      change quotientMap H (F (rootProjection H Δ (a.val+h.val+b.val))) =
        quotientMap H (a.val+h.val+b.val)
      rw [rootProjection_decomp,map_add,map_add,quotientMap_cartan,add_zero]
      rfl
  · apply LinearMap.ext
    rintro ⟨x,y⟩
    change rootProjection H Δ (x.val+y.val) = (x,y)
    simpa only [ZeroMemClass.coe_zero,add_zero] using rootProjection_decomp H Δ x 0 y

theorem rootComplementEquiv_apply (z : nNeg H Δ × nPos H Δ) :
    rootComplementEquiv H Δ z = quotientMap H (z.1.val+z.2.val) := rfl

/-- The signed transpose transports a negative PBW root basis to a positive root basis. -/
def positiveBasis : Basis (Fin (finrank K (nNeg H Δ))) K (nPos H Δ) :=
  (negativeRootBasis H Δ).map (Chevalley.nilradicalEquiv H Δ).symm.toLinearEquiv

/-- The actual quotient uses both root bases and excludes the Cartan directions. -/
def basis : Basis (Fin (finrank K (nNeg H Δ)) ⊕ Fin (finrank K (nNeg H Δ))) K (Space H) :=
  ((negativeRootBasis H Δ).prod (positiveBasis H Δ)).map (rootComplementEquiv H Δ)

/-- The ordinary weights of its negative and positive basis vectors. -/
def basisWeight : (Fin (finrank K (nNeg H Δ)) ⊕ Fin (finrank K (nNeg H Δ))) → H →ₗ[K] K :=
  Sum.elim (negativeRootWeight H Δ) (fun i => -negativeRootWeight H Δ i)

/-- The actual quotient basis is a Cartan eigenbasis. -/
theorem basis_weight (i : Fin (finrank K (nNeg H Δ)) ⊕ Fin (finrank K (nNeg H Δ))) :
    basis H Δ i ∈ LieModule.weightSpace (Space H) (basisWeight H Δ i) := by
  rw [LieModule.mem_weightSpace]
  intro h
  cases i with
  | inl i =>
    let x := negativeRootBasis H Δ i
    have hB : basis H Δ (Sum.inl i) = quotientMap H x.val := by
      simp only [basis,Basis.map_apply,Module.Basis.prod_apply_inl_fst,Module.Basis.prod_apply_inl_snd,rootComplementEquiv_apply,
        ZeroMemClass.coe_zero,add_zero,x]
    rw [hB,← (quotientMap H).map_lie]
    change quotientMap H ⁅(h:L),x.val⁆ = (negativeRootWeight H Δ i h) • quotientMap H x.val
    rw [lie_negativeRootBasis,map_smul]
  | inr i =>
    let y := positiveBasis H Δ i
    let t := Chevalley.nilradicalEquiv H Δ
    let β := negativeRootWeight H Δ i h
    have ht : t y = negativeRootBasis H Δ i := t.apply_symm_apply _
    have hmap : t (RelativeBorel.nilradicalOperator H Δ h y) =
        -CENegativeCartan.nilradicalOperator H Δ h (t y) := RelativeBorel.signed_operator H Δ h y
    have hy : RelativeBorel.nilradicalOperator H Δ h y = -β • y := by
      apply t.injective
      change t (RelativeBorel.nilradicalOperator H Δ h y) = t ((-β) • y)
      have hs : t ((-β) • y) = (-β) • t y := t.toLinearEquiv.map_smul (-β) y
      rw [hmap,hs,ht]
      change -(CENegativeCartan.nilradicalOperator H Δ h (negativeRootBasis H Δ i)) =
        -β • negativeRootBasis H Δ i
      rw [neg_smul]
      congr 1
      exact Subtype.ext (lie_negativeRootBasis H Δ h i)
    have hB : basis H Δ (Sum.inr i) = quotientMap H y.val := by
      simp only [basis,Basis.map_apply,Module.Basis.prod_apply_inr_fst,Module.Basis.prod_apply_inr_snd,rootComplementEquiv_apply,
        ZeroMemClass.coe_zero,zero_add,y]
    rw [hB,← (quotientMap H).map_lie]
    have hc := congrArg (fun x : nPos H Δ => x.val) hy
    change ⁅(h:L),y.val⁆ = -β • y.val at hc
    change quotientMap H ⁅(h:L),y.val⁆ = -β • quotientMap H y.val
    rw [hc,map_smul]

include Δ in
/-- The exterior powers of the Cartan quotient have their ordinary weight decomposition. -/
theorem exterior_weightSemisimple (n : ℕ) : WeightSemisimple K H (⋀[K]^n (Space H)) := by
  let I := Fin (finrank K (nNeg H Δ)) ⊕ Fin (finrank K (nNeg H Δ))
  let e := Fintype.equivFin I
  let b := (basis H Δ).reindex e
  let θ (i : Fin (Fintype.card I)) := basisWeight H Δ (e.symm i)
  let χ (i : Set.powersetCard (Fin (Fintype.card I)) n) :=
    ∑ j : Fin n, θ (Set.powersetCard.ofFinEmbEquiv.symm i j)
  apply weightSemisimple_of_basis (b.exteriorPower n) χ
  intro i h
  have hb (j : Fin (Fintype.card I)) : ⁅h,b j⁆ = θ j h • b j := by
    simp only [b,Basis.reindex_apply]
    exact (LieModule.mem_weightSpace _ _).mp (basis_weight H Δ (e.symm j)) h
  simpa only [χ,LinearMap.sum_apply] using
    ExteriorPowerAction.lie_exteriorBasis b n h (fun j => θ j h) hb i

end BGG.Lie.CartanQuotient

