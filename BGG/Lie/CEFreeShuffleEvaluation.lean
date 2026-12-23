import BGG.Lie.CEFreeShuffle

noncomputable section
namespace BGG.CEAugmentation
open scoped TensorProduct
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
local notation "U" => UniversalEnvelopingAlgebra R L

@[simp] theorem prependExterior_tmul_wedge (n : ℕ) (x : L) (v : Fin n → L) :
    prependExterior n (x ⊗ₜ[R] exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti R (n+1) (Matrix.vecCons x v) := by
  simp [prependExterior, TensorProduct.lift.tmul]

/-- An empty second block leaves just the identity shuffle. -/
private theorem emptyShuffle_subsingleton (α : Type*) :
    Subsingleton (Equiv.Perm.ModSumCongr α (Fin 0)) := by
  let e := Equiv.sumEmpty α (Fin 0)
  have h : Function.Surjective (Equiv.Perm.sumCongrHom α (Fin 0)) := by
    intro σ
    refine ⟨(e.permCongr σ, 1), ?_⟩
    apply Equiv.ext
    intro z
    rcases z with x | j
    · change e.symm (e (σ (Sum.inl x))) = σ (Sum.inl x)
      exact e.symm_apply_apply _
    · exact Fin.elim0 j
  constructor
  intro a b
  induction a using Quotient.inductionOn' with | _ a =>
    induction b using Quotient.inductionOn' with | _ b =>
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      exact h _

theorem freeBracketWedge_zero_wedge (v : Fin 2 → L) :
    freeBracketWedge 0 (exteriorPower.ιMulti R 2 v) =
      -exteriorPower.ιMulti R 1 (Matrix.vecCons ⁅v 0, v 1⁆ (fun i : Fin 0 => i.elim0)) := by
  classical
  letI := emptyShuffle_subsingleton (Fin 2)
  let σ : Equiv.Perm (Fin 2 ⊕ Fin 0) := 1
  let q : Equiv.Perm.ModSumCongr (Fin 2) (Fin 0) := Quotient.mk'' σ
  have hsum := Fintype.sum_subsingleton
    (AlternatingMap.domCoprod.summand (CEBracketBoundary.bracketAlt (R := R) (L := L))
      (exteriorPower.ιMulti R 0)) q
  simp only [freeBracketWedge, LinearMap.neg_apply,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, LinearMap.compAlternatingMap_apply,
    AlternatingMap.domDomCongr_apply, AlternatingMap.domCoprod_apply,
    hsum, q, AlternatingMap.domCoprod.summand_mk'',
    σ, map_one, one_smul, MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
    AlternatingMap.coe_multilinearMap, prependExterior_tmul_wedge]
  congr 2
  funext i
  fin_cases i
  rfl

theorem freeBoundaryHigher_tmul_wedge (n : ℕ) (u : U) (v : Fin (n+2) → L) :
    freeBoundaryHigher n (u ⊗ₜ[R] exteriorPower.ιMulti R (n+2) v) =
      u • (freeActionWedge (n+1) (exteriorPower.ιMulti R (n+2) v) +
        (1 : U) ⊗ₜ[R] freeBracketWedge n (exteriorPower.ιMulti R (n+2) v)) := rfl

end BGG.CEAugmentation
