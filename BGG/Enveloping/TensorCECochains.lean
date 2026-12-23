import BGG.Enveloping.TensorCohomology

/-! Cochains on the tensored free CE complex and ordinary cochains with dual coefficients. -/

noncomputable section

namespace BGG.EnvelopingTensorCochains

open CategoryTheory CEAugmentation
open scoped ModuleCat.Algebra TensorProduct
attribute [-instance] ModuleCat.Hom.instModule ModuleCat.instSMulHom

universe u

variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L] [NeZero (2 : K)]
variable (E : Type u) [AddCommGroup E] [Module K E]
  [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "C" => freeChainComplex (K := K) (L := L)
local notation "T" => ModuleCat.of U K
local notation "D" => EnvelopingTensorCohomology.Coefficient (K := K) (L := L) E
local notation "F" => EnvelopingTensorHom.tensorFunctor (K := K) (L := L) E
attribute [local instance] freeTrivialModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private def rawEquiv (n : ℕ) : ((F).obj ((C).X n) ⟶ T) ≃ ((⋀[K]^n L) →ₗ[K] D) :=
  (EnvelopingTensorHom.homEquiv E ((C).X n) T).trans
    ((Equiv.ofBijective ModuleCat.Hom.hom ModuleCat.hom_bijective).trans
      (CEFreeCochains.cochainEquiv n).toEquiv)

private theorem raw_eval (n : ℕ) (f : (F).obj ((C).X n) ⟶ T) (w : ⋀[K]^n L) (e : E) :
    EnvelopingTensorCohomology.coefficientEquivDual E (rawEquiv E n f w) e =
      f.hom (EnvelopingTensorCohomology.tensorPure E ((C).X n) e ((1 : U) ⊗ₜ[K] w)) := rfl

/-- Equivariant currying and evaluation on the unit identify the two actual cochain spaces. -/
def cochainEquiv (n : ℕ) : ((F).obj ((C).X n) ⟶ T) ≃ₗ[K] ((⋀[K]^n L) →ₗ[K] D) where
  toEquiv := rawEquiv E n
  map_add' f g := by
    apply LinearMap.ext
    intro w
    apply (EnvelopingTensorCohomology.coefficientEquivDual E).injective
    apply LinearMap.ext
    intro e
    simp only [LinearMap.add_apply, map_add, raw_eval]
    rfl
  map_smul' r f := by
    apply LinearMap.ext
    intro w
    apply (EnvelopingTensorCohomology.coefficientEquivDual E).injective
    apply LinearMap.ext
    intro e
    simp only [LinearMap.smul_apply, RingHom.id_apply, map_smul, raw_eval]
    change (Center.augmentation : U →ₐ[K] K) (algebraMap K U r) * _ = r * _
    rw [AlgHom.commutes]
    rfl

theorem eval (n : ℕ) (f : (F).obj ((C).X n) ⟶ T) (w : ⋀[K]^n L) (e : E) :
    EnvelopingTensorCohomology.coefficientEquivDual E (cochainEquiv E n f w) e =
      f.hom (EnvelopingTensorCohomology.tensorPure E ((C).X n) e ((1 : U) ⊗ₜ[K] w)) :=
  raw_eval E n f w e

/-- The cochain comparison intertwines the actual differential on both complexes. -/
theorem cochainEquiv_d (n : ℕ) (f : (F).obj ((C).X n) ⟶ T) :
    cochainEquiv E (n+1) ((F).map ((C).d (n+1) n) ≫ f) =
      CEFreeCochains.differential n (cochainEquiv E n f) := by
  let a := EnvelopingTensorHom.adjunction (K := K) (L := L) E
  let g := EnvelopingTensorHom.homEquiv E ((C).X n) T f
  have hn := a.homEquiv_naturality_left ((C).d (n+1) n) f
  change EnvelopingTensorHom.homEquiv E ((C).X (n+1)) T ((F).map ((C).d (n+1) n) ≫ f) =
    (C).d (n+1) n ≫ g at hn
  change CEFreeCochains.cochainEquiv (n+1)
    (EnvelopingTensorHom.homEquiv E ((C).X (n+1)) T ((F).map ((C).d (n+1) n) ≫ f)).hom =
      CEFreeCochains.differential n (CEFreeCochains.cochainEquiv n g.hom)
  rw [hn, freeChainComplex_d]
  change CEFreeCochains.cochainEquiv (n+1) (g.hom.comp (freeBoundaryU n)) =
    CEFreeCochains.cochainEquiv (n+1) ((CEFreeCochains.extend (CEFreeCochains.cochainEquiv n g.hom)).comp
      (freeBoundaryU n))
  rw [show CEFreeCochains.extend (CEFreeCochains.cochainEquiv n g.hom) = g.hom from
    (CEFreeCochains.cochainEquiv n).symm_apply_apply g.hom]

end BGG.EnvelopingTensorCochains

attribute [instance] ModuleCat.Hom.instModule ModuleCat.instSMulHom
