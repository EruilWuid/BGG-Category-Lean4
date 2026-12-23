import BGG.CategoryO.JointClassCoordinates

/-! The Verma and simple bases on a joint block are indexed by its
distinct highest weights rather than repeated Weyl labels. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationBlockClasses
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetBlock JointFamilies
open TranslationVermaFiltration
open Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "Wt" => H →ₗ[K] K
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "χ" => Center.centralCharacter H Δ
local notation "B₀" => RationalRootBaseTransport.base (rootSystem H) Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "dot" => Center.dotAction H Δ
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
local notation "B" => TranslationRootCosetBlock.Block H Δ
local notation "propB" => TranslationRootCosetBlock.property H Δ
local notation "J" => centralCategoryToO H Δ
local notation "V" => TranslationVermaFiltration.orbitVerma H Δ
local notation "S" => TranslationIntegralEquivalence.orbitSimple H Δ
open JointComponentMaps
local notation "lab" => TranslationRootCosetBlock.label H Δ
local notation "G" => GrothendieckGroup H Δ
local notation "E" => CharacterObject H Δ
variable (lam : H →ₗ[K] K)
local notation "K₀" => KZero H Δ lam
local notation "π" => JointComponentMaps.componentFunctor H Δ (lab lam)


abbrev Labels := {ν : H →ₗ[K] K // lab ν = lab lam}

def projectedBasis (b : Basis (Wt) ℤ (G))
    (hp : ∀ ν, classInclusion H Δ lam (classProjection H Δ lam (b ν)) =
      if lab ν = lab lam then b ν else 0) :
    Basis (Labels H Δ lam) ℤ (K₀) := by
  let f := classProjection H Δ lam
  let g := classInclusion H Δ lam
  let v := fun i : Labels H Δ lam => f (b i.val)
  have hi : LinearIndependent ℤ v := by
    apply LinearIndependent.of_comp g
    have he : g ∘ v = b ∘ Subtype.val := by
      funext i
      exact (hp i.val).trans (ite_eq_left i.property)
    rw [he]
    exact b.linearIndependent.comp _ Subtype.val_injective
  let sp := Submodule.span ℤ (Set.range v)
  refine Basis.mk hi ?_
  intro x hx
  clear hx
  obtain ⟨y,rfl⟩ := classProjection_surjective H Δ lam x
  change f y ∈ sp
  have hy : y ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq];trivial
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ν,rfl⟩ := hx
    by_cases he : lab ν = lab lam
    · exact Submodule.subset_span (Set.mem_range_self (f:=v) (⟨ν,he⟩ : Labels H Δ lam))
    · have hz : f (b ν) = 0 := by
        apply classInclusion_injective H Δ lam
        rw [map_zero]
        exact (hp ν).trans (ite_eq_right he)
      rw [hz]; exact sp.zero_mem
  | zero => rw [map_zero];exact sp.zero_mem
  | add _ _ _ _ hu hv => rw [map_add];exact sp.add_mem hu hv
  | smul a _ _ hu => rw [map_smul];exact sp.smul_mem a hu

theorem projectedBasis_apply (b : Basis (Wt) ℤ (G))
    (hp : ∀ ν, classInclusion H Δ lam (classProjection H Δ lam (b ν)) =
      if lab ν = lab lam then b ν else 0) (i : Labels H Δ lam) :
    classInclusion H Δ lam (projectedBasis H Δ lam b hp i) = b i.val := by
  unfold projectedBasis
  rw [Basis.mk_apply]
  exact (hp i.val).trans (ite_eq_left i.property)

def simpleBasis : Basis (Labels H Δ lam) ℤ (K₀) :=
  projectedBasis H Δ lam _ (project_simple_class H Δ lam)

def vermaBasis : Basis (Labels H Δ lam) ℤ (K₀) :=
  projectedBasis H Δ lam _ (project_verma_class H Δ lam)

theorem label_mem (w : W) (hw : w.val ∈ rootCosetStabilizer H (lam+ρ)) :
    lab (dot w.val lam) = lab lam :=
  Prod.ext ((dot_coset_iff H Δ lam w).mpr hw)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))

theorem simpleBasis_apply (w : W) (hw : w.val ∈ rootCosetStabilizer H (lam+ρ)) :
    simpleBasis H Δ lam ⟨_,label_mem H Δ lam w hw⟩ =
      classOf H Δ lam (simple H Δ lam w hw) := by
  apply classInclusion_injective H Δ lam
  rw [simpleBasis,projectedBasis_apply,GrothendieckGroup.simpleBasis_apply,classInclusion_apply]
  exact GrothendieckGroup.classOf_eq_of_equiv (LinearEquiv.refl _ _)

theorem vermaBasis_apply (w : W) (hw : w.val ∈ rootCosetStabilizer H (lam+ρ)) :
    vermaBasis H Δ lam ⟨_,label_mem H Δ lam w hw⟩ =
      classOf H Δ lam (verma H Δ lam w hw) := by
  apply classInclusion_injective H Δ lam
  rw [vermaBasis,projectedBasis_apply,GrothendieckGroup.vermaBasis_apply,classInclusion_apply]
  exact GrothendieckGroup.classOf_eq_of_equiv (LinearEquiv.refl _ _)

end BGG.TranslationBlockClasses
