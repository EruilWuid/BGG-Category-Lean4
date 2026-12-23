import BGG.CategoryO.StandardFiltrationCriterion
import BGG.CategoryO.BGGReciprocity

/-! Kernels of surjections between standard-filtered modules (§3.7). -/
noncomputable section
namespace BGG.StandardFiltrationCriterion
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

attribute [local instance] criterion_noetherian criterion_enoughProjectives criterion_hasExt

/-- The kernel of an epimorphism between two objects with actual finite Verma
flags also admits a finite Verma flag. -/
theorem kernel_has_vermaFiltration
    {X Y : CategoryO.{u,u,u} K L H (nPos H Δ)} (f : X ⟶ Y) (hf : Function.Surjective f.hom.hom)
    (F : VermaFiltration (M := X.obj) H Δ) (G : VermaFiltration (M := Y.obj) H Δ) :
    Nonempty (VermaFiltration (M := f.hom.hom.ker) H Δ) := by
  let R := f.hom.hom.ker
  let N := criterionObj H Δ (X.property.submodule R)
  let k : N ⟶ X := ObjectProperty.homMk (ModuleCat.ofHom R.subtype)
  let S := ShortComplex.mk k f (by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => x.property)
  have hs : S.ShortExact := by
    apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
      (categoryOInclusion K L H (nPos H Δ))
    apply ModuleCat.shortComplex_shortExact
    · intro x
      exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
    · exact R.subtype_injective
    · exact hf
  apply has_vermaFiltration_of_ext_one_vanish H Δ (τ) (hτ) N
  intro ν
  let Z := HighestWeightDuality.dualVermaObj H Δ (τ) (hτ) ν
  let : Subsingleton (Ext S.X₂ Z 1) :=
    StandardFiltration.ext_succ_dualVerma_subsingleton H Δ (τ) (hτ) 0 X F ν
  let : Subsingleton (Ext S.X₃ Z 2) :=
    StandardFiltration.ext_succ_dualVerma_subsingleton H Δ (τ) (hτ) 1 Y G ν
  exact kernel_ext_one_subsingleton H Δ hs Z

/-- The exercise's case of an arbitrary epimorphism to a single Verma module. -/
theorem kernel_of_verma_quotient
    (X : CategoryO.{u,u,u} K L H (nPos H Δ)) (lam : Wt)
    (f : X ⟶ NativeVermaExtensions.vermaObj H Δ lam) (hf : Function.Surjective f.hom.hom)
    (F : VermaFiltration (M := X.obj) H Δ) :
    Nonempty (VermaFiltration (M := f.hom.hom.ker) H Δ) :=
  kernel_has_vermaFiltration H Δ f hf F
    (StandardFiltration.single (Δ := Verma.Space H Δ) lam (LinearEquiv.refl U _))

end BGG.StandardFiltrationCriterion
