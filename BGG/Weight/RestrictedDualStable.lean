import BGG.CategoryO.Predicates
import BGG.Enveloping.Action

/-! The sum of ordinary weight spaces is stable under a weight-decomposed Lie algebra. -/
noncomputable section
namespace BGG
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
variable (H : LieSubalgebra K L)

/-- The weight sum, without assuming it equals the whole representation. -/
def ordinaryWeightPart : Submodule K V :=
  ⨆ χ : H →ₗ[K] K, (LieModule.weightSpace V χ).toSubmodule

theorem lie_mem_weightSpace_add (α χ : H →ₗ[K] K) {x : L} {v : V}
    (hx : x ∈ LieModule.weightSpace L α) (hv : v ∈ LieModule.weightSpace V χ) :
    ⁅x,v⁆ ∈ LieModule.weightSpace V (α+χ) := by
  rw [LieModule.mem_weightSpace] at hx hv ⊢
  intro h
  change ⁅(h : L),⁅x,v⁆⁆ = (α h + χ h) • ⁅x,v⁆
  rw [leibniz_lie]
  have hx' : ⁅(h : L),x⁆ = α h • x := hx h
  have hv' : ⁅(h : L),v⁆ = χ h • v := hv h
  rw [hx', hv', smul_lie, lie_smul, add_smul]

/-- Root decomposition of the acting algebra suffices for stability of the weight sum. -/
theorem ordinaryWeightPart_lie_mem (hL : WeightSemisimple K H L)
    (x : L) {v : V} (hv : v ∈ ordinaryWeightPart (V := V) H) :
    ⁅x,v⁆ ∈ ordinaryWeightPart (V := V) H := by
  let W := ordinaryWeightPart (V := V) H
  have hroot (α : H →ₗ[K] K) (x : L) (hx : x ∈ LieModule.weightSpace L α) :
      ∀ v ∈ W, ⁅x,v⁆ ∈ W := by
    have hw : W ≤ W.comap (LieModule.toEnd K L V x) := by
      apply iSup_le
      intro χ v hv
      exact (le_iSup (fun ψ : H →ₗ[K] K => (LieModule.weightSpace V ψ).toSubmodule) (α+χ))
        (lie_mem_weightSpace_add H α χ hx hv)
    exact fun v hv => hw hv
  let f : L →ₗ[K] V := (LieModule.toEnd K L V).toLinearMap.flip v
  have hall : (⊤ : Submodule K L) ≤ W.comap f := by
    rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr hL]
    exact iSup_le fun α x hx => hroot α x hx v hv
  exact hall (by trivial)

/-- The ordinary weight part as an actual Lie submodule. -/
def ordinaryWeightLieSubmodule (hL : WeightSemisimple K H L) : LieSubmodule K L V :=
  { ordinaryWeightPart (V := V) H with
    lie_mem := fun {x v} hv => ordinaryWeightPart_lie_mem H hL x hv }

end BGG

