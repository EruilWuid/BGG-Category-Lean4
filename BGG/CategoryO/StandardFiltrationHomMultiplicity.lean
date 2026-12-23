import BGG.CategoryO.StandardFiltrationHomSteps

set_option maxHeartbeats 4000000
noncomputable section
namespace BGG.StandardFiltration
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
local instance : EnoughProjectives (CategoryO.{u,u,u} K L H (nPos H Δ)) := CategoryO.enoughProjectives H Δ
local instance : HasExt.{u} (CategoryO.{u,u,u} K L H (nPos H Δ)) :=
  hasExt_of_enoughProjectives.{u} (CategoryO.{u,u,u} K L H (nPos H Δ))

/-- Hom into a dual Verma counts the successive Verma factors in an actual flag. -/
theorem finrank_hom_dualVerma_eq_multiplicity (M : CategoryO.{u,u,u} K L H (nPos H Δ))
    (F : VermaFiltration (M:=M.obj) H Δ) (ν : H →ₗ[K] K) :
    Module.finrank K (M ⟶ HighestWeightDuality.dualVermaObj H Δ τ hτ ν) = F.multiplicity ν := by
  classical
  let Y := HighestWeightDuality.dualVermaObj H Δ τ hτ ν
  let c (n : ℕ) : ℕ := if hi : n < F.length then if F.label ⟨n,hi⟩ = ν then 1 else 0 else 0
  have hs : ∀ n ≤ F.length, Module.finrank K (flagStepObj H Δ M F n ⟶ Y) =
      ∑ i ∈ Finset.range n, c i := by
    intro n
    induction n with
    | zero =>
      intro _
      have hzero (x : F.step 0) : x = 0 := by
        apply Subtype.ext
        exact F.zero.le x.property
      letI : Subsingleton (flagStepObj H Δ M F 0 ⟶ Y) := ⟨fun f g => by
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rw [hzero x,map_zero,map_zero]⟩
      simp [Module.finrank_zero_of_subsingleton]
    | succ n ih =>
      intro hn
      let i : Fin F.length := ⟨n,by omega⟩
      let S := flagStepSequence H Δ M F i
      letI : Subsingleton (Ext S.X₃ Y 1) := HighestWeightExt.verma_dualVerma_subsingleton H Δ τ hτ (F.label i) ν
      letI := categoryO_hom_finite H Δ S.X₂ Y
      have ha := finrank_hom_of_ext_zero (K:=K) (flagStepSequence_shortExact H Δ M F i) Y
      change Module.finrank K (flagStepObj H Δ M F (n+1) ⟶ Y) =
        Module.finrank K (flagStepObj H Δ M F n ⟶ Y) +
        Module.finrank K (NativeVermaExtensions.vermaObj H Δ (F.label i) ⟶ Y) at ha
      rw [ha,ih (by omega),native_verma_dualVerma_finrank H Δ τ hτ,Finset.sum_range_succ]
      have hn' : n < F.length := by omega
      simp [c,hn',i]
  let e : flagStepObj H Δ M F F.length ≅ M :=
    ObjectProperty.isoMk _ (LinearEquiv.ofTop (F.step F.length) F.exhaustive).toModuleIso
  have he := (Linear.homCongr K e (Iso.refl Y)).finrank_eq
  rw [← he,hs F.length le_rfl,← Fin.sum_univ_eq_sum_range]
  simp only [c,dite_eq_left (Fin.isLt _)]
  simp [multiplicity,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole]
end BGG.StandardFiltration


