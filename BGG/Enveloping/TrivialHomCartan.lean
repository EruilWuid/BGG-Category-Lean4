import BGG.Enveloping.WeightedComplex
import BGG.Enveloping.WeightTensor
import BGG.Lie.CEFreeAugmented

/-! The usual Cartan operator on enveloping morphisms into the trivial module. -/

noncomputable section

namespace BGG.EnvelopingTrivialHom

open CategoryTheory EnvelopingWeightedComplex
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] CEAugmentation.freeTrivialModule
attribute [-instance] ModuleCat.Hom.instModule ModuleCat.instSMulHom

universe u v

variable {K H L : Type u} [Field K] [NeZero (2 : K)] [LieRing H] [LieAlgebra K H]
  [LieRing.IsNilpotent H] [LieRing L] [LieAlgebra K L]
variable {I : Type v} {b : Module.Basis I K L} {χ : I → H →ₗ[K] K}
variable {X Y Z : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)}

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "T" => ModuleCat.of U K
local notation "ι" => UniversalEnvelopingAlgebra.ι K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem iota_trivial (x : L) (c : T) : ι x • c = 0 := by
  change (Center.augmentation : U →ₐ[K] K) (ι x) * (c : K) = 0
  rw [Center.augmentation_iota, zero_mul]

private def precomposeLie (A : Term b χ X) (h : H) (f : X ⟶ Z) : X →ₗ[K] Z := by
  letI := A.lieRing
  letI := A.lie
  exact -((f.hom.restrictScalars K).comp (LieModule.toEnd K H X h))

private theorem precomposeLie_iota (A : Term b χ X) (hz : ∀ (x : L) (z : Z), ι x • z = 0)
    (h : H) (f : X ⟶ Z) (x : L) (z : X) :
    precomposeLie A h f (ι x • z) = ι x • precomposeLie A h f z := by
  letI := A.lieRing
  letI := A.lie
  rw [hz]
  have hf (y : L) (v : X) : f.hom (ι y • v) = 0 := by
    rw [map_smul, hz]
  let g := precomposeLie A h f
  have hzero : (g.compRight K).comp (EnvelopingHomogeneous.generator (K := K) (L := L) X) = 0 := by
    apply b.ext
    intro i
    apply LinearMap.ext
    intro v
    have he := LinearMap.congr_fun
      ((EnvelopingWeightTensor.shifts_iff_cartan A.semisimple (χ i)
        (EnvelopingHomogeneous.generator X (b i))).mp (A.shifts i) h) v
    change ⁅h,ι (b i) • v⁆ = ι (b i) • ⁅h,v⁆ + χ i h • (ι (b i) • v) at he
    change -f.hom ⁅h,ι (b i) • v⁆ = 0
    rw [he, map_add, hf]
    have hs : f.hom (χ i h • (ι (b i) • v)) = χ i h • f.hom (ι (b i) • v) :=
      (f.hom.restrictScalars K).map_smul _ _
    rw [hs, hf, smul_zero, add_zero, neg_zero]
  exact LinearMap.congr_fun (LinearMap.congr_fun hzero x) z

/-- The Cartan operator on equivariant maps to a trivial target is negative precomposition. -/
def onMorphism (A : Term b χ X) (hz : ∀ (x : L) (z : Z), ι x • z = 0)
    (h : H) (f : X ⟶ Z) : X ⟶ Z :=
  ModuleCat.ofHom (envelopingMapOfIota (precomposeLie A h f) (precomposeLie_iota A hz h f))

theorem onMorphism_apply (A : Term b χ X) (hz : ∀ (x : L) (z : Z), ι x • z = 0)
    (h : H) (f : X ⟶ Z) (x : X) :
    letI := A.lieRing
    (onMorphism A hz h f).hom x = -f.hom ⁅h,x⁆ := rfl

/-- The Cartan operator is a field-linear operator on the actual Hom space. -/
def operator (A : Term b χ X) (hz : ∀ (x : L) (z : Z), ι x • z = 0)
    (h : H) : Module.End K (X ⟶ Z) where
  toFun := onMorphism A hz h
  map_add' f g := by
    letI := A.lieRing
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [onMorphism_apply, ModuleCat.hom_add, LinearMap.add_apply, neg_add]
  map_smul' r f := by
    letI := A.lieRing
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [onMorphism_apply, ModuleCat.hom_smul, LinearMap.smul_apply, RingHom.id_apply, smul_neg]

/-- Precomposition with a weight-preserving morphism commutes with this operator. -/
theorem natural (A : Term b χ X) (B : Term b χ Y) (p : X ⟶ Y) (hp : Preserves A B p)
    (hz : ∀ (x : L) (z : Z), ι x • z = 0) (h : H) (f : Y ⟶ Z) :
    operator A hz h (p ≫ f) = p ≫ operator B hz h f := by
  letI := A.lieRing
  letI := A.lie
  letI := B.lieRing
  letI := B.lie
  apply ModuleCat.hom_ext
  apply LinearMap.restrictScalars_injective K
  apply linearMap_ext_weight A.semisimple
  intro μ x
  have hx := (LieModule.mem_weightSpace μ x.val).mp x.property h
  have hy := hp μ x
  rw [zero_add] at hy
  have hz := (LieModule.mem_weightSpace μ _).mp hy h
  change -f.hom (p.hom ⁅h,x.val⁆) = -f.hom ⁅h,p.hom x.val⁆
  rw [hx]
  change -f.hom ((p.hom.restrictScalars K) (μ h • x.val)) =
    -f.hom ⁅h,(p.hom.restrictScalars K) x.val⁆
  rw [map_smul, ← hz]

end BGG.EnvelopingTrivialHom

attribute [instance] ModuleCat.Hom.instModule ModuleCat.instSMulHom
