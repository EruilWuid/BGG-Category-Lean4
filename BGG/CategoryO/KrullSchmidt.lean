import BGG.CategoryO.KrullSchmidtExistence
import BGG.CategoryO.KrullSchmidtUnique
import BGG.CategoryO.FiniteLengthTheorem
import BGG.CategoryO.Abelian

/-! Humphreys §1.11. Krull--Schmidt existence and uniqueness in the actual
category O. Finite sums are expressed by finite products of underlying
modules. The matching consists of isomorphisms in the full subcategory. -/
set_option Elab.async false
noncomputable section
namespace BGG.KrullSchmidt
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
abbrev Cat := CategoryO.{u,u,u} K L H (nPos H Δ)
local notation "O" => Cat H Δ
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

theorem in_categoryO (M : O) :
    ∃ (I : Type) (_ : Fintype I) (P : I → O),
      (∀ i, ModuleIndecomposable U (P i).obj) ∧ Nonempty (M.obj ≃ₗ[U] (∀ i, ↥(P i).obj)) := by
  let : IsNoetherianRing U := enveloping_isNoetherianRing
  let := (isFiniteLength_iff_isNoetherian_isArtinian.mp (M.property.isFiniteLength H Δ)).2
  obtain ⟨I,ht,P,hp,⟨a⟩⟩ := decomposes (R:=U) (A:=M.obj)
  have ho (i : I) : categoryOProperty K L H (nPos H Δ) (P i) := by
    let f := a.symm.toLinearMap.comp (LinearMap.single U (fun j => ↥(P j)) i)
    apply categoryOProperty_of_injective K L H (nPos H Δ) (ModuleCat.ofHom f) _ M.property
    intro x y he
    have hxy := congrFun (a.symm.injective he) i
    simpa only [LinearMap.single_apply, Pi.single_eq_same] using hxy
  exact ⟨I,ht,fun i => ⟨P i,ho i⟩,hp,⟨a⟩⟩

theorem unique_in_categoryO (M : O) {I J : Type} [Fintype I] [Fintype J] (P : I → O) (Q : J → O)
    (p : M.obj ≃ₗ[U] (∀ i, ↥(P i).obj)) (q : M.obj ≃ₗ[U] (∀ j, ↥(Q j).obj))
    (hp : ∀ i, ModuleIndecomposable U (P i).obj) (hq : ∀ j, ModuleIndecomposable U (Q j).obj) :
    ∃ σ : I ≃ J, ∀ i, Nonempty (P i ≅ Q (σ i)) := by
  obtain ⟨σ,hσ⟩ := unique (fun i => (P i).obj) (fun j => (Q j).obj)
    (M.property.isFiniteLength H Δ) p q hp hq
  refine ⟨σ,fun i => ?_⟩
  obtain ⟨e⟩ := hσ i
  exact ⟨ObjectProperty.isoMk _ e.toModuleIso⟩

end BGG.KrullSchmidt
