import BGG.CategoryO.TranslationFunctors
import BGG.CategoryO.CentralProjectionFullFlag
import BGG.Verma.FiniteTensorMultiplicity

noncomputable section
namespace BGG.TranslationVermaFiltration
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CategoryO BGG.TranslationFunctors
open scoped ModuleCat.Algebra TensorProduct Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
set_option maxHeartbeats 1600000

/-- A Verma module bundled in any block with its actual central character. -/
def blockVerma (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (η : H →ₗ[K] K) (hη : Center.centralCharacter H Δ η = χ) : CentralCategory H Δ χ :=
  ⟨ModuleCat.of _ (Verma.Space H Δ η),verma_mem_centralBlock H Δ χ η hη⟩

/-- The actual Verma at a Weyl label, bundled in the original central character. -/
abbrev orbitVerma (lam : H →ₗ[K] K) (w : (rootSystem H).weylGroup) :=
  blockVerma H Δ (Center.centralCharacter H Δ lam) (Center.dotAction H Δ w.val lam)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))

/-- A native flag with one label of multiplicity one and no others gives a module equivalence. -/
theorem singletonFlag {A Λ M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    {D : Λ → Type*} [∀ i, AddCommGroup (D i)] [∀ i, Module A (D i)]
    (F : StandardFiltration (A := A) D M) (ν : Λ)
    (h1 : F.multiplicity ν = 1) (h0 : ∀ μ, μ ≠ ν → F.multiplicity μ = 0) :
    Nonempty (M ≃ₗ[A] D ν) := by
  classical
  have hall (i : Fin F.length) : F.label i = ν := by
    by_contra h
    have hn : 0 < F.multiplicity (F.label i) := by
      change 0 < Nat.card {j : Fin F.length // F.label j = F.label i}
      rw [Nat.card_eq_fintype_card,Fintype.card_pos_iff]
      exact ⟨⟨i,rfl⟩⟩
    rw [h0 _ h] at hn
    omega
  have hlen : F.length = 1 := by
    simpa [CentralProjectionFullFlag.count_eq_sum,hall] using h1
  let i : Fin F.length := ⟨0,by omega⟩
  have hf := F.factor i
  change (F.step 1 ⧸ (F.step 0).comap (F.step 1).subtype) ≃ₗ[A] D (F.label i) at hf
  rw [F.zero,Submodule.comap_bot,Submodule.ker_subtype,hall] at hf
  have htop : F.step 1 = ⊤ := by rw [← hlen]; exact F.exhaustive
  exact ⟨(LinearEquiv.ofTop (F.step 1) htop).symm.trans
    ((Submodule.quotEquivOfEqBot _ rfl).symm.trans hf)⟩

section Finite
variable (E : Type u) [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E] [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]
  [Module.Finite K E]

/-- The ordinary weight multiplicity of the finite factor under its restricted Borel action. -/
def factorCharacter (ν : H →ₗ[K] K) : ℕ := by
  letI := TensorIdentity.restrictedModule (E := E) (bPos H Δ).incl
  letI := TensorIdentity.restrictedTower (E := E) (bPos H Δ).incl
  letI := TensorIdentity.restrictedComm (E := E) (bPos H Δ).incl
  exact BorelFlag.cartanCharacter H Δ E ν

/-- Projected tensor-Verma flag on the actual value of the block functor. -/
theorem exists_flag (χ ψ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (η : H →ₗ[K] K) (hη : Center.centralCharacter H Δ η = χ) :
    ∃ F : VermaFiltration (M := ((between H Δ E χ ψ).obj (blockVerma H Δ χ η hη)).obj) H Δ,
      ∀ μ, F.multiplicity μ = if ψ = (Center.centralCharacter H Δ μ : _ → K)
        then factorCharacter H Δ E (μ-η) else 0 := by
  let X := (centralCategoryToO H Δ χ).obj (blockVerma H Δ χ η hη)
  let Y := (tensorFunctor H Δ E).obj X
  obtain ⟨F,_,hm⟩ := Verma.exists_finite_tensorVermaFiltration_with_multiplicities
    (E := E) H Δ η
  letI := tensorEnvelopingModule (K := K) (L := L) (M := E) (N := Verma.Space H Δ η)
  let e : E ⊗[K] Verma.Space H Δ η ≃ₗ[UniversalEnvelopingAlgebra K L] Y.obj :=
    tensorEnvelopingEquiv (K := K) (L := L) (N := Verma.Space H Δ η) (Q := X.obj)
      (LinearEquiv.refl _ E) (show Verma.Space H Δ η ≃ₗ[UniversalEnvelopingAlgebra K L] X.obj
        from LinearEquiv.refl _ _)
  obtain ⟨G,hg⟩ := CentralProjectionFullFlag.exists_projectedFlag H Δ ψ Y.property (F.transport e)
  refine ⟨G,?_⟩
  intro μ
  refine (hg μ).trans ?_
  exact congrArg (fun z : ℕ => if (ψ : _ → K) = (Center.centralCharacter H Δ μ : _ → K) then z else 0) ((F.transport_multiplicity e μ).trans (hm μ))

/-- When exactly one retained weight has multiplicity one, the actual translated object is
isomorphic in the target block to that Verma module. -/
theorem iso_of_single_retained (χ ψ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (η ν : H →ₗ[K] K) (hη : Center.centralCharacter H Δ η = χ)
    (hν : Center.centralCharacter H Δ ν = ψ)
    (hone : factorCharacter H Δ E (ν-η) = 1)
    (hothers : ∀ μ, Center.centralCharacter H Δ μ = ψ → μ ≠ ν → factorCharacter H Δ E (μ-η) = 0) :
    Nonempty ((between H Δ E χ ψ).obj (blockVerma H Δ χ η hη) ≅ blockVerma H Δ ψ ν hν) := by
  classical
  obtain ⟨F,hF⟩ := exists_flag H Δ E χ ψ η hη
  have h1 : F.multiplicity ν = 1 := by rw [hF,if_pos (congrArg (fun c : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K => (c : _ → K)) hν.symm),hone]
  have h0 (μ : H →ₗ[K] K) (hne : μ ≠ ν) : F.multiplicity μ = 0 := by
    rw [hF]
    split
    · rename_i hc
      exact hothers μ (AlgHom.ext fun z => (congrFun hc z).symm) hne
    · rfl
  obtain ⟨e⟩ := singletonFlag F ν h1 h0
  exact ⟨ObjectProperty.isoMk _ e.toModuleIso⟩

end Finite
end BGG.TranslationVermaFiltration
