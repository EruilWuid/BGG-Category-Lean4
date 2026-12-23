import BGG.CategoryO.ProjectiveHomBound
import BGG.CategoryO.StandardFiltrationHom
import BGG.CategoryO.DualityCharacter

set_option maxHeartbeats 4000000
noncomputable section
namespace BGG.ProjectiveClassification
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)

theorem dualVerma_top_weight_finrank_le_one (μ : H →ₗ[K] K) :
    let N := HighestWeightDuality.dualVermaObj H Δ τ hτ μ
    letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=N.obj)
    letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=N.obj)
    Module.finrank K (LieModule.weightSpace N.obj μ) ≤ 1 := by
  let N := HighestWeightDuality.dualVermaObj H Δ τ hτ μ
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=N.obj)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=N.obj)
  have hc := congrFun (CategoryODuality.formalCharacter_obj H Δ τ hτ
    (NativeVermaExtensions.vermaObj H Δ μ)) μ
  have hb := congrFun (CategoryODuality.formalCharacter_bundle H (Verma.Space H Δ μ)) μ
  letI := Verma.lieRingModule H Δ μ
  letI := Verma.lieModule H Δ μ
  have hv : BGG.formalCharacter H (Verma.Space H Δ μ) μ = 1 := by
    change (weightCharacter (M:=Verma.Space H Δ μ) μ : ℤ) = 1
    simp only [Verma.character_highest, Nat.cast_one]
  have h : (Module.finrank K (LieModule.weightSpace N.obj μ) : ℤ) = 1 :=
    hc.trans (hb.trans hv)
  have hnat : Module.finrank K (LieModule.weightSpace N.obj μ) = 1 := by exact_mod_cast h
  exact hnat.le

/-- The actual Hom from the projective cover to its matching dual Verma is one dimensional. -/
theorem finrank_P_hom_dualVerma_self (μ : H →ₗ[K] K) :
    Module.finrank K (P H Δ μ ⟶ HighestWeightDuality.dualVermaObj H Δ τ hτ μ) = 1 := by
  let N := HighestWeightDuality.dualVermaObj H Δ τ hτ μ
  have hle := (finrank_P_hom_le_weightSpace H Δ μ N).trans
    (dualVerma_top_weight_finrank_le_one H Δ τ hτ μ)
  have hd : Module.finrank K (NativeVermaExtensions.vermaObj H Δ μ ⟶ N) = 1 := by
    simpa using StandardFiltration.native_verma_dualVerma_finrank H Δ τ hτ μ μ
  letI := Module.nontrivial_of_finrank_pos (R:=K) (M:=(NativeVermaExtensions.vermaObj H Δ μ ⟶ N))
    (by rw [hd]; exact Nat.zero_lt_one)
  obtain ⟨g,hg⟩ := exists_ne (0 : NativeVermaExtensions.vermaObj H Δ μ ⟶ N)
  obtain ⟨q,hq,_⟩ := P_surjects_verma H Δ μ
  let q' : P H Δ μ ⟶ NativeVermaExtensions.vermaObj H Δ μ :=
    ObjectProperty.homMk q.hom
  have : Epi q' := (categoryO_epi_iff_surjective H (nPos H Δ) _).mpr hq
  have hn : q' ≫ g ≠ 0 := by
    intro hz
    apply hg
    exact (cancel_epi q').mp (by simpa using hz)
  letI : Nontrivial (P H Δ μ ⟶ N) := ⟨⟨q' ≫ g,0,hn⟩⟩
  letI := categoryO_hom_finite H Δ (P H Δ μ) N
  exact Nat.le_antisymm hle (Module.finrank_pos (R:=K) (M:=(P H Δ μ ⟶ N)))
end BGG.ProjectiveClassification









