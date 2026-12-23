import BGG.CategoryO.ProjectiveCentral
import BGG.Center.RootCosetCompatibility

noncomputable section
namespace BGG.CategoryO
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

private theorem central_pow_smul
    (M : ModuleCat.{max u v} (UniversalEnvelopingAlgebra K L))
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) (n : ℕ) (m : M) :
    ((Center.centralAction (M:=M) z - algebraMap K (Module.End K M) (χ z))^n) m =
      (z.val - algebraMap K (UniversalEnvelopingAlgebra K L) (χ z))^n • m := by
  have he : (Algebra.lsmul K K M)
      (z.val - algebraMap K (UniversalEnvelopingAlgebra K L) (χ z)) =
      Center.centralAction (M:=M) z - algebraMap K (Module.End K M) (χ z) := by
    rw [map_sub, AlgHom.commutes]
    rfl
  rw [← he, ← map_pow]
  rfl

/-- Elementwise generalized central character in enveloping-action form. -/
theorem mem_centralCharacterSpace_iff_smul
    (M : ModuleCat.{max u v} (UniversalEnvelopingAlgebra K L))
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) (m : M) :
    m ∈ Center.centralCharacterSpace χ ↔
      ∀ z : Subalgebra.center K (UniversalEnvelopingAlgebra K L), ∃ n : ℕ,
        (z.val - algebraMap K (UniversalEnvelopingAlgebra K L) (χ z))^n • m = 0 := by
  rw [Center.mem_centralCharacterSpace]
  simp only [central_pow_smul]

/-- Every module homomorphism preserves generalized central-character components. -/
theorem map_mem_centralCharacterSpace
    {M N : ModuleCat.{max u v} (UniversalEnvelopingAlgebra K L)}
    (f : M →ₗ[UniversalEnvelopingAlgebra K L] N)
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    {m : M} (hm : m ∈ Center.centralCharacterSpace χ) :
    f m ∈ Center.centralCharacterSpace χ := by
  rw [mem_centralCharacterSpace_iff_smul] at hm ⊢
  intro z
  obtain ⟨n,hn⟩ := hm z
  exact ⟨n, by rw [← map_smul, hn, map_zero]⟩

/-- Surjections in O remain surjective on each generalized central character. -/
theorem exists_centralCharacter_preimage
    {M N : ModuleCat.{max u v} (UniversalEnvelopingAlgebra K L)}
    (hM : IsInCategoryO K L H (nPos H Δ) M)
    (f : M →ₗ[UniversalEnvelopingAlgebra K L] N) (hf : Function.Surjective f)
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    {y : N} (hy : y ∈ Center.centralCharacterSpace χ) :
    ∃ x ∈ Center.centralCharacterSpace χ, f x = y := by
  classical
  obtain ⟨x,hx⟩ := hf y
  have hxs : x ∈ ⨆ ψ, Center.centralCharacterSpace (K:=K) (L:=L) (M:=M) ψ := by
    rw [Center.centralCharacterSpace_iSup_eq_top H Δ hM]
    trivial
  obtain ⟨a,ha,hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hxs
  have hsum₀ : ∑ ψ ∈ a.support, a ψ = x := hsum
  have hsum' : ∑ ψ ∈ a.support, f (a ψ) = y := by rw [← map_sum, hsum₀, hx]
  have hfa (ψ) : f (a ψ) ∈ Center.centralCharacterSpace ψ :=
    map_mem_centralCharacterSpace f ψ (ha ψ)
  have hd := (iSupIndep_def.mp (Center.centralCharacterSpace_independent (M:=N))) χ
  by_cases hm : χ ∈ a.support
  · refine ⟨a χ,ha χ,?_⟩
    have he : y - f (a χ) = ∑ ψ ∈ a.support.erase χ, f (a ψ) := by
      have hh := Finset.sum_erase_add a.support (fun ψ => f (a ψ)) hm
      rw [hsum'] at hh
      exact sub_eq_iff_eq_add.mpr hh.symm
    have hyw : y - f (a χ) ∈ Center.centralCharacterSpace χ := sub_mem hy (hfa χ)
    have hyo : y - f (a χ) ∈ ⨆ ψ, ⨆ (_ : ψ ≠ χ), Center.centralCharacterSpace (K:=K) (L:=L) (M:=N) ψ := by
      rw [he]
      apply Submodule.sum_mem
      intro ψ hψ
      exact Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem
        (Finset.mem_erase.mp hψ).1 (hfa ψ))
    exact (sub_eq_zero.mp (Submodule.disjoint_def.mp hd _ hyw hyo)).symm
  · have hyo : y ∈ ⨆ ψ, ⨆ (_ : ψ ≠ χ), Center.centralCharacterSpace (K:=K) (L:=L) (M:=N) ψ := by
      rw [← hsum']
      apply Submodule.sum_mem
      intro ψ hψ
      have hne : ψ ≠ χ := by rintro rfl; exact hm hψ
      exact Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem hne (hfa ψ))
    have hz : y = 0 := Submodule.disjoint_def.mp hd _ hy hyo
    exact ⟨0,(Center.centralCharacterSpace χ).zero_mem, by simp [hz]⟩

/-- A central component, bundled with its actual category O structure. -/
theorem centralCharacterSpace_blockProperty
    (M : ModuleCat.{max u v} (UniversalEnvelopingAlgebra K L))
    (hM : categoryOProperty K L H (nPos H Δ) M)
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) :
    centralBlockProperty H Δ χ (ModuleCat.of (UniversalEnvelopingAlgebra K L)
      (Center.centralCharacterSpace (K:=K) (L:=L) (M:=M) χ)) := by
  refine ⟨categoryOProperty_of_isInCategoryO H Δ
    (Center.centralCharacterSpace_isInCategoryO H Δ hM χ), ?_⟩
  intro z m
  obtain ⟨n,hn⟩ := (mem_centralCharacterSpace_iff_smul M χ m.val).mp m.property z
  exact ⟨n, Subtype.ext hn⟩
end BGG.CategoryO

namespace BGG.CategoryO
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The dominant Verma module as an object of the original category O. -/
@[reducible] def vermaObject (lam : H →ₗ[K] K) : BGG.CategoryO.{u,v,max u v} K L H (nPos H Δ) :=
  ⟨ModuleCat.of (UniversalEnvelopingAlgebra K L) (Verma.Space H Δ lam),
    (verma_centralBlockProperty H Δ lam).1⟩

/-- A dot-maximal Verma module is projective in the entire original category O.
Central decomposition is used to lift through arbitrary epimorphisms. -/
theorem verma_projective_in_categoryO (lam : H →ₗ[K] K)
    (hmax : ∀ g : (rootSystem H).weylGroup,
      WeightLE (k:=K) (fun i : Δ.support => (rootSystem H).root i) lam
        (Center.dotAction H Δ g lam) → Center.dotAction H Δ g lam = lam) :
    Projective (vermaObject H Δ lam) := by
  let A := UniversalEnvelopingAlgebra K L
  let χ := Center.centralCharacter H Δ lam
  let P : ObjectProperty (ModuleCat.{max u v} A) := centralBlockProperty H Δ χ
  let V : P.FullSubcategory := ⟨ModuleCat.of A (Verma.Space H Δ lam),
    verma_centralBlockProperty H Δ lam⟩
  have : Projective V := verma_projective_of_dot_maximal H Δ lam hmax
  constructor
  intro E X f q hq
  let ES := Center.centralCharacterSpace (K:=K) (L:=L) (M:=E.obj) χ
  let XS := Center.centralCharacterSpace (K:=K) (L:=L) (M:=X.obj) χ
  let EB : P.FullSubcategory := ⟨ModuleCat.of A ES,
    centralCharacterSpace_blockProperty H Δ E.obj E.property χ⟩
  let XB : P.FullSubcategory := ⟨ModuleCat.of A XS,
    centralCharacterSpace_blockProperty H Δ X.obj X.property χ⟩
  let qlin : ES →ₗ[A] XS :=
    (q.hom.hom.comp ES.subtype).codRestrict XS (fun x =>
      map_mem_centralCharacterSpace q.hom.hom χ x.property)
  let qb : EB ⟶ XB := ObjectProperty.homMk (ModuleCat.ofHom qlin)
  have hqs : Function.Surjective qlin := by
    intro y
    obtain ⟨x,hx,hxy⟩ := exists_centralCharacter_preimage H Δ E.property q.hom.hom
      ((categoryO_epi_iff_surjective H (nPos H Δ) q).mp hq) χ y.property
    exact ⟨⟨x,hx⟩, Subtype.ext hxy⟩
  have : Epi (P.ι.map qb) := (ModuleCat.epi_iff_surjective _).mpr hqs
  have : Epi qb := P.ι.epi_of_epi_map inferInstance
  let flin : Verma.Space H Δ lam →ₗ[A] XS := f.hom.hom.codRestrict XS (by
    intro x
    apply map_mem_centralCharacterSpace f.hom.hom χ
    rw [mem_centralCharacterSpace_iff_smul]
    exact fun z => (verma_centralBlockProperty H Δ lam).2 z x)
  let fb : V ⟶ XB := ObjectProperty.homMk (ModuleCat.ofHom flin)
  obtain ⟨s,hs⟩ := Projective.factors fb qb
  refine ⟨ObjectProperty.homMk (ModuleCat.ofHom (ES.subtype.comp s.hom.hom)), ?_⟩
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact congrArg Subtype.val (congrArg (fun t : V ⟶ XB => t.hom x) hs)
end BGG.CategoryO




