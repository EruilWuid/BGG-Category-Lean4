import BGG.Enveloping.HomogeneousMaps
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-! Taking the weight-preserving part of an enveloping chain map. -/

noncomputable section

namespace BGG.EnvelopingWeightedComplex

open CategoryTheory CategoryTheory.Limits
open scoped ModuleCat.Algebra

universe u v

variable {K H L : Type u} [Field K] [LieRing H] [LieAlgebra K H]
  [LieRing.IsNilpotent H] [LieRing L] [LieAlgebra K L]
variable {I : Type v} {b : Module.Basis I K L} {χ : I → H →ₗ[K] K}

local notation "U" => UniversalEnvelopingAlgebra K L
set_option backward.isDefEq.respectTransparency false

/-- A weight decomposition with the given common shifts for a basis of Lie generators. -/
structure Term (b : Module.Basis I K L) (χ : I → H →ₗ[K] K) (X : ModuleCat.{u} U) where
  lieRing : LieRingModule H X
  lie : letI := lieRing; LieModule K H X
  semisimple : letI := lieRing; letI := lie; WeightSemisimple K H X
  shifts : letI := lieRing; letI := lie
    ∀ i, WeightHomogeneous.Shifts (χ i) (EnvelopingHomogeneous.generator X (b i))

variable {X Y Z : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)}

/-- An enveloping morphism is weight-preserving for the two specified Cartan actions. -/
def Preserves (A : Term b χ X) (B : Term b χ Y) (f : X ⟶ Y) : Prop :=
  letI := A.lieRing
  letI := A.lie
  letI := B.lieRing
  letI := B.lie
  WeightHomogeneous.Shifts (0 : H →ₗ[K] K) (f.hom.restrictScalars K)

/-- A morphism intertwining the specified Cartan actions preserves weights. -/
theorem preserves_of_lie (A : Term b χ X) (B : Term b χ Y) (f : X ⟶ Y)
    (hcomm : letI := A.lieRing; letI := B.lieRing
      ∀ (h : H) (x : X), f.hom ⁅h,x⁆ = ⁅h,f.hom x⁆) : Preserves A B f := by
  letI := A.lieRing
  letI := A.lie
  letI := B.lieRing
  letI := B.lie
  intro μ x
  rw [zero_add, LieModule.mem_weightSpace]
  intro h
  change ⁅h, f.hom x.val⁆ = μ h • f.hom x.val
  rw [← hcomm h x.val, (LieModule.mem_weightSpace μ x.val).mp x.property h]
  exact (f.hom.restrictScalars K).map_smul _ _

/-- Weight-preserving enveloping morphisms are closed under composition. -/
theorem preserves_comp (A : Term b χ X) (B : Term b χ Y) (C : Term b χ Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : Preserves A B f) (hg : Preserves B C g) : Preserves A C (f ≫ g) := by
  intro μ x
  have hy := hf μ x
  rw [zero_add] at hy
  exact hg μ ⟨_, hy⟩

/-- The weight-preserving part is again an enveloping morphism. -/
def part (A : Term b χ X) (B : Term b χ Y) (f : X ⟶ Y) : X ⟶ Y :=
  letI := A.lieRing
  letI := A.lie
  letI := B.lieRing
  letI := B.lie
  ModuleCat.ofHom (EnvelopingHomogeneous.mapPart b χ A.semisimple B.semisimple A.shifts B.shifts f.hom)

theorem preserves_part (A : Term b χ X) (B : Term b χ Y) (f : X ⟶ Y) :
    Preserves A B (part A B f) := by
  letI := A.lieRing
  letI := A.lie
  letI := B.lieRing
  letI := B.lie
  exact EnvelopingHomogeneous.mapPart_shifts_zero b χ A.semisimple B.semisimple A.shifts B.shifts f.hom

theorem part_eq (A : Term b χ X) (B : Term b χ Y) (f : X ⟶ Y) (hf : Preserves A B f) :
    part A B f = f := by
  letI := A.lieRing
  letI := A.lie
  letI := B.lieRing
  letI := B.lie
  apply ModuleCat.hom_ext
  apply LinearMap.restrictScalars_injective K
  exact WeightHomogeneous.part_eq A.semisimple B.semisimple (f.hom.restrictScalars K) hf

/-- The part commutes with postcomposition by a weight-preserving map. -/
theorem part_postcompose (A : Term b χ X) (B : Term b χ Y) (C : Term b χ Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) (hg : Preserves B C g) :
    part A C (f ≫ g) = part A B f ≫ g := by
  letI := A.lieRing
  letI := A.lie
  letI := B.lieRing
  letI := B.lie
  letI := C.lieRing
  letI := C.lie
  apply ModuleCat.hom_ext
  apply LinearMap.restrictScalars_injective K
  exact WeightHomogeneous.part_postcompose A.semisimple B.semisimple C.semisimple
    (f.hom.restrictScalars K) (g.hom.restrictScalars K) hg

/-- The part commutes with precomposition by a weight-preserving map. -/
theorem part_precompose (A : Term b χ X) (B : Term b χ Y) (C : Term b χ Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : Preserves A B f) :
    part A C (f ≫ g) = f ≫ part B C g := by
  letI := A.lieRing
  letI := A.lie
  letI := B.lieRing
  letI := B.lie
  letI := C.lieRing
  letI := C.lie
  apply ModuleCat.hom_ext
  apply LinearMap.restrictScalars_injective K
  exact WeightHomogeneous.part_precompose A.semisimple B.semisimple C.semisimple
    (g.hom.restrictScalars K) (f.hom.restrictScalars K) hf

/-- A chain complex with weight-semisimple terms and weight-preserving differentials. -/
structure Weights (b : Module.Basis I K L) (χ : I → H →ₗ[K] K)
    (C : ChainComplex (ModuleCat.{u} U) ℕ) where
  term : ∀ i, Term b χ (C.X i)
  differential : ∀ i j, Preserves (term i) (term j) (C.d i j)

variable {C D : ChainComplex (ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) ℕ}

/-- Taking the part degree by degree preserves the chain-map equations. -/
def chainPart (A : Weights b χ C) (B : Weights b χ D) (f : C ⟶ D) : C ⟶ D where
  f i := part (A.term i) (B.term i) (f.f i)
  comm' i j _ := by
    rw [← part_postcompose (A.term i) (B.term i) (B.term j) (f.f i) (D.d i j) (B.differential i j),
      ← part_precompose (A.term i) (A.term j) (B.term j) (C.d i j) (f.f j) (A.differential i j),
      f.comm i j]

theorem chainPart_preserves (A : Weights b χ C) (B : Weights b χ D) (f : C ⟶ D) (i : ℕ) :
    Preserves (A.term i) (B.term i) ((chainPart A B f).f i) :=
  preserves_part (A.term i) (B.term i) (f.f i)

/-- The ordinary lift of the identity between projective resolutions can be made weight-preserving. -/
def lift (P Q : ProjectiveResolution X) (A : Weights b χ P.complex) (B : Weights b χ Q.complex) :
    P.complex ⟶ Q.complex :=
  chainPart A B (ProjectiveResolution.lift (𝟙 X) P Q)

/-- The projected lift still intertwines the augmentations in degree zero. -/
theorem lift_commutes_zero (P Q : ProjectiveResolution X)
    (A : Weights b χ P.complex) (B : Weights b χ Q.complex) (Z' : Term b χ X)
    (hP : Preserves (A.term 0) Z' (P.π.f 0)) (hQ : Preserves (B.term 0) Z' (Q.π.f 0)) :
    (lift P Q A B).f 0 ≫ Q.π.f 0 = P.π.f 0 := by
  let f := ProjectiveResolution.lift (𝟙 X) P Q
  have hp := part_postcompose (A.term 0) (B.term 0) Z' (f.f 0) (Q.π.f 0) hQ
  have hf : f.f 0 ≫ Q.π.f 0 = P.π.f 0 :=
    (ProjectiveResolution.lift_commutes_zero (𝟙 X) P Q).trans (Category.comp_id _)
  exact hp.symm.trans ((congrArg (part (A.term 0) Z') hf).trans (part_eq _ _ _ hP))

/-- The projected lift intertwines the augmentations as chain maps. -/
theorem lift_commutes (P Q : ProjectiveResolution X)
    (A : Weights b χ P.complex) (B : Weights b χ Q.complex) (Z' : Term b χ X)
    (hP : Preserves (A.term 0) Z' (P.π.f 0)) (hQ : Preserves (B.term 0) Z' (Q.π.f 0)) :
    lift P Q A B ≫ Q.π = P.π := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | zero => exact lift_commutes_zero P Q A B Z' hP hQ
  | succ n =>
    exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 X (n+1) (by simp)).eq_of_tgt _ _

/-- Projective resolutions with these weight decompositions admit a comparison whose two
chain maps preserve weights in every degree. -/
def homotopyEquiv (P Q : ProjectiveResolution X)
    (A : Weights b χ P.complex) (B : Weights b χ Q.complex) (Z' : Term b χ X)
    (hP : Preserves (A.term 0) Z' (P.π.f 0)) (hQ : Preserves (B.term 0) Z' (Q.π.f 0)) :
    HomotopyEquiv P.complex Q.complex where
  hom := lift P Q A B
  inv := lift Q P B A
  homotopyHomInvId := by
    refine ProjectiveResolution.liftHomotopy (𝟙 X) _ _ ?_ ?_
    · rw [Category.assoc, lift_commutes Q P B A Z' hQ hP, lift_commutes P Q A B Z' hP hQ] <;> simp
    · simp
  homotopyInvHomId := by
    refine ProjectiveResolution.liftHomotopy (𝟙 X) _ _ ?_ ?_
    · rw [Category.assoc, lift_commutes P Q A B Z' hP hQ, lift_commutes Q P B A Z' hQ hP] <;> simp
    · simp

end BGG.EnvelopingWeightedComplex
