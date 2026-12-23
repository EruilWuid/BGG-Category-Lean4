import BGG.CategoryO.Abelian
import BGG.CategoryO.VermaExtensions
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

noncomputable section
namespace BGG
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular LieModule
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] (H N : LieSubalgebra K L) [LieRing.IsNilpotent H]

/-- Epimorphisms in the native category O are precisely surjective module maps. -/
theorem categoryO_epi_iff_surjective {X Y : CategoryO.{u,v,w} K L H N} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f.hom := by
  constructor
  · intro h
    have : Epi ((categoryOInclusion K L H N).map f) := inferInstance
    exact (ModuleCat.epi_iff_surjective _).mp this
  · intro h
    have : Epi ((categoryOInclusion K L H N).map f) :=
      (ModuleCat.epi_iff_surjective _).mpr h
    exact (categoryOInclusion K L H N).epi_of_epi_map this

/-- Monomorphisms in the native category O are precisely injective module maps. -/
theorem categoryO_mono_iff_injective {X Y : CategoryO.{u,v,w} K L H N} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f.hom := by
  constructor
  · intro h
    have : Mono ((categoryOInclusion K L H N).map f) := inferInstance
    exact (ModuleCat.mono_iff_injective _).mp this
  · intro h
    have : Mono ((categoryOInclusion K L H N).map f) :=
      (ModuleCat.mono_iff_injective _).mpr h
    exact (categoryOInclusion K L H N).mono_of_mono_map this

variable [CharZero K] [LieAlgebra.HasTrivialRadical K L]
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
  {E X : Type*} [AddCommGroup E] [Module K E]
  [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]
  [AddCommGroup X] [Module K X]
  [Module (UniversalEnvelopingAlgebra K L) X]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) X]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K X]

/-- Actual lifting of every Verma map through a surjection in O, when the
source has no weights one simple root above the Verma highest weight. -/
theorem IsInCategoryO.verma_lift_of_no_higher_weights
    (hE : IsInCategoryO K L H (nPos H Δ) E) (μ : H →ₗ[K] K)
    (q : E →ₗ[UniversalEnvelopingAlgebra K L] X) (hq : Function.Surjective q)
    (f : Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] X)
    (habove : ∀ (i : Δ.support) (v : E),
      (∀ h : H, UniversalEnvelopingAlgebra.ι K (h:L) • v =
        (μ + (generatorBasis H Δ).baseSupp i) h • v) → v = 0) :
    ∃ s : Verma.Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] E,
      q.comp s = f := by
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=E)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=E)
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=X)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=X)
  let := Verma.lieRingModule H Δ μ
  let := Verma.lieModule H Δ μ
  have hgen : f (Verma.generator H Δ μ) ∈ weightSpace X μ := by
    apply (mem_weightSpace _ _).mpr
    intro h
    change UniversalEnvelopingAlgebra.ι K (h:L) • f _ = _
    rw [← map_smul, HighestWeightQuotient.cartan_generator H (nPos H Δ) μ]
    exact (f.restrictScalars K).map_smul _ _
  obtain ⟨v,hv,hqv⟩ := exists_weight_preimage hE.2.1
    ((envelopingLinearMapToLie q).restrictLie H) hq μ hgen
  have he (i : Δ.support) : ⁅(generatorBasis H Δ).e i,v⁆ = 0 := by
    apply habove i
    intro h
    change ⁅(h:L),⁅(generatorBasis H Δ).e i,v⁆⁆ = _
    have hr : ⁅(h:L), (generatorBasis H Δ).e i⁆ =
        (generatorBasis H Δ).baseSupp i h • (generatorBasis H Δ).e i :=
      ((generatorBasis H Δ).baseSupp_apply_smul_e i h).symm
    rw [leibniz_lie, hr, smul_lie]
    have hvh := (mem_weightSpace μ v).mp hv h
    change ⁅(h:L),v⁆ = μ h • v at hvh
    rw [hvh, lie_smul, LinearMap.add_apply, add_smul, add_comm]
  have hhighest : HighestWeightQuotient.IsHighestWeight H (nPos H Δ) μ v := by
    refine ⟨?_, (mem_weightSpace μ v).mp hv⟩
    intro x
    exact lie_eq_zero_of_mem_lieSpan_generators (generatorBasis H Δ).e v he x.property
  refine ⟨HighestWeightQuotient.lift H (nPos H Δ) μ hhighest, ?_⟩
  apply HighestWeightQuotient.hom_ext H (nPos H Δ) μ
  change q (HighestWeightQuotient.lift H (nPos H Δ) μ hhighest
    (HighestWeightQuotient.generator H (nPos H Δ) μ)) = _
  rw [HighestWeightQuotient.lift_generator]
  exact hqv

end BGG

namespace BGG
open CategoryTheory
universe u v w
variable {R : Type u} [Ring R]

/-- Quotient closure suffices to detect epimorphisms in a full module subcategory. -/
theorem moduleProperty_surjective_of_epi
    (P : ObjectProperty (ModuleCat.{w} R))
    (hquot : ∀ (Y : ModuleCat.{w} R), P Y → ∀ S : Submodule R Y,
      P (ModuleCat.of R (Y ⧸ S)))
    {X Y : P.FullSubcategory} (f : X ⟶ Y) [Epi f] : Function.Surjective f.hom := by
  let S := f.hom.hom.range
  let Z : P.FullSubcategory := ⟨ModuleCat.of R (Y.obj ⧸ S), hquot Y.obj Y.property S⟩
  let g : Y ⟶ Z := ObjectProperty.homMk (ModuleCat.ofHom S.mkQ)
  let z : Y ⟶ Z := ObjectProperty.homMk 0
  have he : f ≫ g = f ≫ z := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    ext x
    exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨x,rfl⟩
  have hg : g = z := (cancel_epi f).mp he
  intro y
  have hy : S.mkQ y = 0 := congrArg (fun t : Y ⟶ Z => t.hom y) hg
  exact (Submodule.Quotient.mk_eq_zero S).mp hy
end BGG
