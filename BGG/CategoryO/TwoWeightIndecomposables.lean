import BGG.CategoryO.TwoWeightDiagram
import BGG.CategoryO.ProjectiveTwoStandardTerms

/-! Classification for the two-weight block of §3.12. -/
set_option Elab.async false
noncomputable section
namespace BGG.TwoWeight
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "hτ" => Chevalley.rootAntiInvolution_cartan H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
open CategoryODuality
local notation "F" => CategoryTheory.Equivalence.functor (chevalleyEquivalence H Δ)
local notation "VM" => CategoryO.vermaObject H Δ
local notation "L₀" => NativeVermaExtensions.simpleObj H Δ
local notation "P" => ProjectiveClassification.P H Δ
open ProjectiveClassification
local notation "cc" => Center.centralCharacter H Δ
local notation "cov" => simpleCover H Δ
local notation "DV" => HighestWeightDuality.dualVermaObj H Δ (τ) (hτ)
variable {lam μ : H →ₗ[K] K}

variable (X : CategoryO.{u,u,u} K L H (nPos H Δ))

/-- A quotient onto an actual simple in the same central fibre. -/
theorem simple_quotient_in_fiber (η : Wt)
    (hc : CategoryO.HasGeneralizedCentralCharacter (cc η) X.obj) [Nontrivial X.obj] :
    ∃ (ν : Wt) (f : X ⟶ L₀ ν), Function.Surjective f.hom.hom ∧ cc ν = cc η := by
  obtain ⟨ν,f,hf⟩ := exists_nonzero_simple_quotient H Δ X
  let : IsSimpleModule U (L₀ ν).obj := Verma.simpleQuotient_isSimple H Δ ν
  have hs : Function.Surjective f.hom.hom := LinearMap.surjective_of_ne_zero (by
    intro hz
    apply hf
    apply ObjectProperty.hom_ext
    exact ModuleCat.hom_ext hz)
  have hν := CategoryO.HasGeneralizedCentralCharacter.of_surjective (cc η) f.hom.hom hs hc
  let : Nontrivial (L₀ ν).obj := IsSimpleModule.nontrivial U _
  exact ⟨ν,f,hs,CategoryO.scalar_character_eq_of_generalized (cc η) (cc ν) hν
    (Center.central_smul_simpleQuotient H Δ ν)⟩

theorem Pair.indecomposable_cases (h : Pair H Δ lam μ)
    (hp : Projective (VM lam)) (ha : IsAtom (Verma.maximalSubmodule H Δ lam))
    (hc : CategoryO.HasGeneralizedCentralCharacter (cc lam) X.obj)
    (hind : ModuleIndecomposable U X.obj) :
    Nonempty (X ≅ L₀ lam) ∨ Nonempty (X ≅ L₀ μ) ∨ Nonempty (X ≅ VM lam) ∨
      Nonempty (X ≅ DV lam) ∨ Nonempty (X ≅ P μ) := by
  obtain ⟨d⟩ := h.diagram H Δ hp ha
  let : Nontrivial X.obj := hind.1
  let : Nontrivial (L₀ lam).obj := (Verma.simpleQuotient_isSimple H Δ lam).nontrivial
  let : Nontrivial (L₀ μ).obj := (Verma.simpleQuotient_isSimple H Δ μ).nontrivial
  let : Nontrivial (VM lam).obj := ⟨⟨_,_,Verma.generator_ne_zero H Δ lam⟩⟩
  let : Nontrivial (P μ).obj := (P_indecomposable H Δ μ).1
  let : Nontrivial (DV lam).obj := by
    by_contra! hzero
    have ht : d.drop.hom.hom.ker = ⊤ := by
      apply top_unique
      intro x _
      exact Subsingleton.elim _ _
    exact d.drop_lt.ne_top ht
  apply d.classify hind
  have he : cc lam = cc μ := (h.fiber lam).mpr (Or.inr rfl)
  obtain ⟨ν,f,hf,hν⟩ := simple_quotient_in_fiber H Δ X lam hc
  rcases (h.fiber ν).mp (hν.trans he) with rfl|rfl
  · exact Or.inr ⟨f,hf⟩
  · exact Or.inl ⟨f,hf⟩

end BGG.TwoWeight
