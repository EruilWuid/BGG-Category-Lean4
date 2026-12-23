import BGG.CategoryO.HomFiniteCategory
import BGG.CategoryO.ProjectiveEnough
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-! Finiteness of the actual Ext spaces, by dimension shifting. -/
noncomputable section
namespace BGG.ExtFinite
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
universe u v w

section General
variable {K : Type u} [Field K] {C : Type v} [Category.{w} C]
  [Abelian C] [Linear K C] [HasExt C] [EnoughProjectives C]

/-- Finite-dimensional Hom spaces imply finite-dimensional Ext spaces
in a linear abelian category with enough projectives. -/
theorem finite_of_hom_finite (hHom : ∀ A B : C, Module.Finite K (A ⟶ B))
    (X Y : C) (n : ℕ) : Module.Finite K (Ext X Y n) := by
  induction n generalizing X with
  | zero =>
    letI := hHom X Y
    exact Module.Finite.of_injective (Ext.linearEquiv₀ (R := K)).toLinearMap
      (Ext.linearEquiv₀ (R := K)).injective
  | succ n ih =>
    obtain ⟨P⟩ := EnoughProjectives.presentation X
    let S := ShortComplex.kernelSequence P.f
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact P.f) inferInstance P.epi
    letI : Projective S.X₂ := P.projective
    letI := ih S.X₁
    exact Module.Finite.of_surjective
      (hS.extClass.precompOfLinear K Y (Nat.add_comm 1 n))
      (fun e => Ext.contravariant_sequence_exact₃ hS Y e
        (Ext.eq_zero_of_projective _) (Nat.add_comm 1 n))
end General

open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local instance extFinite_enoughProjectives :
    EnoughProjectives (CategoryO.{u,u,u} K L H (nPos H Δ)) :=
  CategoryO.enoughProjectives H Δ

local instance extFinite_hasExt :
    HasExt.{u} (CategoryO.{u,u,u} K L H (nPos H Δ)) :=
  hasExt_of_enoughProjectives.{u} (CategoryO.{u,u,u} K L H (nPos H Δ))

/-- Actual native Ext spaces of category O are finite dimensional in every degree. -/
theorem categoryO_ext_finite
    (X Y : CategoryO.{u,u,u} K L H (nPos H Δ)) (n : ℕ) :
    Module.Finite K (Ext X Y n) :=
  finite_of_hom_finite (categoryO_hom_finite H Δ) X Y n

end BGG.ExtFinite
