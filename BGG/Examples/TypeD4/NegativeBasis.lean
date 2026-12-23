import BGG.Examples.TypeD4.GeneratorActions
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Extend seven explicit negative root vectors to an ordered PBW basis. -/

noncomputable section

namespace BGG.Examples.TypeD4.Diagram

open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  {Δ : (rootSystem H).Base} (d : BGG.Examples.TypeD4.Diagram H Δ)

local notation "N" => nNeg H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

/-- Outer generators, their brackets with the central generator, and the central generator. -/
def rootFamily : Fin 7 → N :=
  ![d.lowerRoot 1,d.lowerRoot 2,d.lowerRoot 3,d.centralBracket 1,d.centralBracket 2,d.centralBracket 3,d.lowerRoot 0]

/-- Nonnegative simple coordinates of the seven opposite roots. -/
def rootFamilyCoefficients : Fin 7 → Fin 4 → ℕ :=
  ![![0,1,0,0],![0,0,1,0],![0,0,0,1],![1,1,0,0],![1,0,1,0],![1,0,0,1],![1,0,0,0]]

theorem rootFamilyCoefficients_injective : Function.Injective rootFamilyCoefficients := by
  decide

def rootFamilyWeight (i : Fin 7) : H →ₗ[K] K :=
  -∑ j, (rootFamilyCoefficients i j : K) • d.simpleRoot j

theorem rootFamilyWeight_injective : Function.Injective (fun i => (d.rootFamilyWeight i : H → K)) := by
  intro i j he
  have hind : LinearIndependent K d.simpleRoot := by
    exact (Δ.linearIndepOn_root : LinearIndependent K (fun a : Δ.support => (rootSystem H).root a)).comp d.index d.index.injective
  have heq : d.rootFamilyWeight i = d.rootFamilyWeight j := LinearMap.ext (congrFun he)
  have hc : (fun a => (rootFamilyCoefficients i a : K)) = fun a => (rootFamilyCoefficients j a : K) := by
    apply hind.fintypeLinearCombination_injective
    exact neg_injective heq
  apply rootFamilyCoefficients_injective
  funext a
  exact Nat.cast_injective (congrFun hc a)

theorem rootFamily_ne_zero (i : Fin 7) : (d.rootFamily i : L) ≠ 0 := by
  fin_cases i <;> simp only [rootFamily,Matrix.cons_val_zero,Matrix.cons_val_succ] <;>
    first | exact d.lowerRoot_ne_zero _ | exact d.centralBracket_ne_zero (by decide)

theorem rootFamily_lie (h : H) (i : Fin 7) :
    ⁅(h:L),(d.rootFamily i:L)⁆ = d.rootFamilyWeight i h • (d.rootFamily i:L) := by
  fin_cases i <;>
    simp [rootFamily,rootFamilyWeight,rootFamilyCoefficients,Fin.sum_univ_four,
      LinearMap.add_apply,LinearMap.neg_apply,LinearMap.smul_apply,
      lie_cartan_lowerRoot,lie_cartan_centralBracket]

/-- The seven vectors have distinct root weights and are independent in the negative nilradical. -/
theorem rootFamily_linearIndependent : LinearIndependent K d.rootFamily := by
  have hi := (LieModule.iSupIndep_genWeightSpace K H L).comp
    (f := fun i => (d.rootFamilyWeight i : H → K)) d.rootFamilyWeight_injective
  have hm (i : Fin 7) : (d.rootFamily i:L) ∈ LieModule.genWeightSpace L (d.rootFamilyWeight i : H → K) := by
    apply LieModule.weightSpace_le_genWeightSpace
    rw [LieModule.mem_weightSpace]
    intro h
    exact d.rootFamily_lie h i
  have h := iSupIndep.linearIndependent _ (LieSubmodule.iSupIndep_toSubmodule.mpr hi) hm d.rootFamily_ne_zero
  exact h.of_comp (nNeg H Δ).toSubmodule.subtype

/-- A PBW input basis with the six outer and bracket vectors first in order
and the central generator at the last index. -/
structure OrderedNegativeBasis where
  size : ℕ
  basis : Module.Basis (Fin size) K N
  first : Fin 6 → Fin size
  first_strict : StrictMono first
  last : Fin size
  last_maximal : ∀ i : Fin size, i≤last
  first_lt_last : ∀ i, first i < last
  first_apply : ∀ i, basis (first i) = d.rootFamily i.castSucc
  last_apply : basis last = d.lowerRoot 0

/-- Extend the seven vectors to a basis, then move the central index to the end. -/
def orderedNegativeBasis : OrderedNegativeBasis d := by
  classical
  let li := d.rootFamily_linearIndependent
  let I := Module.Basis.sumExtendIndex li
  let b := Module.Basis.sumExtend li
  letI : Finite (Fin 7 ⊕ I) := b.linearIndependent.finite
  letI : Finite I := Finite.of_injective (Sum.inr : I → Fin 7 ⊕ I) Sum.inr_injective
  letI : Fintype I := Fintype.ofFinite I
  let k := Fintype.card I
  let s : Fin (7+k) := ⟨6,by omega⟩
  let t : Fin (7+k) := ⟨6+k,by omega⟩
  let e₀ : (Fin 7 ⊕ I) ≃ Fin (7+k) :=
    (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin I)).trans finSumFinEquiv
  let e := e₀.trans (Equiv.swap s t)
  let f (i : Fin 6) : Fin (7+k) := Fin.castAdd k i.castSucc
  have hf (i : Fin 6) : e (Sum.inl i.castSucc) = f i := by
    change Equiv.swap s t (f i) = f i
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      have he : i.val=6 := congrArg Fin.val h
      omega
    · intro h
      have he : i.val=6+k := congrArg Fin.val h
      omega
  have ht : e (Sum.inl (6:Fin 7)) = t := by
    change Equiv.swap s t s = t
    exact Equiv.swap_apply_left _ _
  have hb (i : Fin 7) : b (Sum.inl i) = d.rootFamily i := by
    simp [b,Module.Basis.sumExtend] <;> rfl
  refine
    { size := 7+k
      basis := b.reindex e
      first := f
      first_strict := fun i j hij => hij
      last := t
      last_maximal := fun i => Fin.le_iff_val_le_val.mpr (by have := i.isLt; change i.val≤6+k; omega)
      first_lt_last := fun i => Fin.lt_iff_val_lt_val.mpr (by have := i.isLt; change i.val<6+k; omega)
      first_apply := fun i => ?_
      last_apply := ?_ }
  · rw [← hf i,Module.Basis.reindex_apply,Equiv.symm_apply_apply,hb]
  · rw [← ht,Module.Basis.reindex_apply,Equiv.symm_apply_apply,hb]
    rfl

end BGG.Examples.TypeD4.Diagram