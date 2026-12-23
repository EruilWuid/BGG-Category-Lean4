import BGG.CategoryO.RelativeBorelInductionAdjunction
import BGG.CategoryO.RelativeBorelCEProjective
import BGG.CategoryO.TranslationReverseVerma

/-! Free ambient weight modules representing each actual Cartan weight space. -/

noncomputable section

namespace BGG.RelativeWeightProjective

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open RelativeBorel RelativeBorelFreeCE
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

local notation "W" => RelativeWeightModules.Category K L H
local notation "Wᵇ" => RelativeWeightModules.Category K (bPos H Δ) (cartan H Δ)
local notation "G" => relativeRestriction H Δ
local notation "E" => cartanEquiv H Δ
local notation "Idx" => Set.powersetCard (Fin (Module.finrank K (nNeg H Δ))) 0

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- The unique exterior index of degree zero. -/
def zeroIndex : Idx := ⟨∅,Finset.card_empty⟩

theorem eq_zeroIndex (i : Idx) : i = zeroIndex H Δ :=
  Subtype.ext (Finset.card_eq_zero.mp i.property)

/-- The sole free Borel generator in degree zero has the input Cartan weight. -/
theorem fiber_zero_eq (X : Wᵇ) :
    fiber H Δ μ 0 X (zeroIndex H Δ) = LieModule.weightSpace X.obj (restrictWeight H Δ μ) := by
  have hz : Verma.DualCochainFiniteSupport.exteriorBasisWeight H Δ 0 (zeroIndex H Δ) = 0 := by
    simp only [Verma.DualCochainFiniteSupport.exteriorBasisWeight,Finset.sum_of_isEmpty]
  unfold fiber
  rw [hz,sub_zero]

/-- A family over the singleton exterior index is recovered from its value there. -/
def zeroFamilyEquiv (X : Wᵇ) :
    ((i : Idx) → fiber H Δ μ 0 X i) ≃ₗ[K] fiber H Δ μ 0 X (zeroIndex H Δ) := by
  let F : ((i : Idx) → fiber H Δ μ 0 X i) →ₗ[K] fiber H Δ μ 0 X (zeroIndex H Δ) :=
    { toFun := fun f => f (zeroIndex H Δ), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  apply LinearEquiv.ofBijective F
  constructor
  · intro f g h
    funext i
    rw [eq_zeroIndex H Δ i]
    exact h
  · intro x
    refine ⟨fun i => (eq_zeroIndex H Δ i).symm ▸ x,?_⟩
    rfl

/-- Restriction identifies the ordinary ambient weight space with its Borel version. -/
def restrictionWeightEquiv (X : W) :
    LieModule.weightSpace X.obj μ ≃ₗ[K]
      LieModule.weightSpace ((G).obj X).obj (restrictWeight H Δ μ) := by
  let e := restrictionScalars H Δ X.obj
  let F : LieModule.weightSpace X.obj μ →ₗ[K]
      LieModule.weightSpace ((G).obj X).obj (restrictWeight H Δ μ) :=
    ((e.symm.toLinearMap).comp (LieModule.weightSpace X.obj μ).toSubmodule.subtype).codRestrict _
      (restriction_weight H Δ X.obj μ)
  apply LinearEquiv.ofBijective F
  constructor
  · intro x y h
    exact Subtype.ext (e.symm.injective (congrArg
      (fun v : LieModule.weightSpace ((G).obj X).obj (restrictWeight H Δ μ) => v.val) h))
  · intro y
    have hy : e y.val ∈ LieModule.weightSpace X.obj μ := by
      rw [LieModule.mem_weightSpace]
      intro h
      let t := (E) h
      have he := (LieModule.mem_weightSpace (restrictWeight H Δ μ) y.val).mp y.property t
      have hty := congrArg e he
      rw [e.map_smul] at hty
      change (PBW.envelopingMap (bPos H Δ).incl (UniversalEnvelopingAlgebra.ι K (t : bPos H Δ))) •
        e y.val = μ ((E).symm t) • e y.val at hty
      rw [PBW.envelopingMap_iota,(E).symm_apply_apply] at hty
      exact hty
    exact ⟨⟨e y.val,hy⟩,Subtype.ext (e.symm_apply_apply y.val)⟩

theorem restrictionWeightEquiv_symm_apply (X : W)
    (y : LieModule.weightSpace ((G).obj X).obj (restrictWeight H Δ μ)) :
    ((restrictionWeightEquiv H Δ μ X).symm y).val = restrictionScalars H Δ X.obj y.val := by
  let e := restrictionScalars H Δ X.obj
  have h := congrArg
    (fun z : LieModule.weightSpace ((G).obj X).obj (restrictWeight H Δ μ) => z.val)
    ((restrictionWeightEquiv H Δ μ X).apply_symm_apply y)
  change e.symm (((restrictionWeightEquiv H Δ μ X).symm y).val) = y.val at h
  exact e.symm.injective (h.trans (e.symm_apply_apply y.val).symm)

/-- Induce the free Borel module on one homogeneous generator to the ambient weight category. -/
def weightProjective : W := (RelativeBorelInduction.induce H Δ).obj (term H Δ μ 0)

/-- The free ambient weight module is projective in the actual relative category. -/
theorem weightProjective_isProjective : Projective (weightProjective H Δ μ) :=
  (RelativeBorelInduction.adjunction H Δ).map_projective (term H Δ μ 0) (projective_term H Δ μ 0)

/-- Maps from the free ambient weight module are the ordinary Cartan weight space. -/
def homWeightEquiv (X : W) :
    (weightProjective H Δ μ ⟶ X) ≃ₗ[K] LieModule.weightSpace X.obj μ :=
  (TranslationReverseVerma.linearAdjointHom (K := K) (RelativeBorelInduction.adjunction H Δ) _ X).trans
    ((homFiberEquiv H Δ μ 0 ((G).obj X)).trans
      ((zeroFamilyEquiv H Δ μ ((G).obj X)).trans
        ((LinearEquiv.ofEq _ _ (congrArg LieSubmodule.toSubmodule (fiber_zero_eq H Δ μ ((G).obj X)))).trans
          (restrictionWeightEquiv H Δ μ X).symm)))

/-- The actual homogeneous generator comes from the degree-zero Borel free generator at a unit tensor. -/
def weightGenerator : (weightProjective H Δ μ).obj :=
  Induction.tensor (PBW.envelopingMap (bPos H Δ).incl) 1
    (RelativeBorelFreeCE.generator H Δ μ 0 (zeroIndex H Δ))

/-- The representing equivalence evaluates the map on its actual generator. -/
theorem homWeightEquiv_apply (X : W) (f : weightProjective H Δ μ ⟶ X) :
    (homWeightEquiv H Δ μ X f).val = f.hom.hom (weightGenerator H Δ μ) := by
  let u := TranslationReverseVerma.linearAdjointHom (K := K) (RelativeBorelInduction.adjunction H Δ)
    (term H Δ μ 0) X f
  let v := zeroFamilyEquiv H Δ μ ((G).obj X) (homFiberEquiv H Δ μ 0 ((G).obj X) u)
  let h := congrArg LieSubmodule.toSubmodule (fiber_zero_eq H Δ μ ((G).obj X))
  let w : LieModule.weightSpace ((G).obj X).obj (restrictWeight H Δ μ) := LinearEquiv.ofEq _ _ h v
  have hw : w.val = v.val := LinearEquiv.coe_ofEq_apply h v
  have hu : u = RelativeBorelInduction.evaluate H Δ f := by
    change (RelativeBorelInduction.adjunction H Δ).homEquiv (term H Δ μ 0) X f = _
    rw [RelativeBorelInduction.adjunction,Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  change ((restrictionWeightEquiv H Δ μ X).symm w).val = _
  calc
    _ = restrictionScalars H Δ X.obj w.val := restrictionWeightEquiv_symm_apply H Δ μ X w
    _ = restrictionScalars H Δ X.obj v.val := congrArg (restrictionScalars H Δ X.obj) hw
    _ = _ := by
      change restrictionScalars H Δ X.obj
        (u.hom.hom (RelativeBorelFreeCE.generator H Δ μ 0 (zeroIndex H Δ))) = _
      rw [hu]
      rfl

theorem weightGenerator_mem :
    weightGenerator H Δ μ ∈ LieModule.weightSpace (weightProjective H Δ μ).obj μ := by
  let X := weightProjective H Δ μ
  have h := (homWeightEquiv H Δ μ X (𝟙 X)).property
  rwa [homWeightEquiv_apply] at h

end BGG.RelativeWeightProjective

