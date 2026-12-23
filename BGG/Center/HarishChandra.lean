import BGG.Center.PBWProjection
import BGG.Enveloping.Triangular
import BGG.Lie.BorelCharacter

/-! The actual PBW Cartan projection and its restriction to the center.
This is the unshifted Harish-Chandra homomorphism; Weyl invariance and bijectivity
are separate theorems, not assumptions or claims of this file. -/
noncomputable section
namespace BGG.Center
open Module TensorProduct LieAlgebra.IsKilling
open BGG.Lie.RootTriangular BGG.PBW BGG.Enveloping
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The enveloping augmentation, sending every Lie generator to zero. -/
def augmentation {K V : Type*} [CommRing K] [LieRing V] [LieAlgebra K V] :
    UniversalEnvelopingAlgebra K V →ₐ[K] K :=
  UniversalEnvelopingAlgebra.lift K (0 : V →ₗ⁅K⁆ K)

@[simp] theorem augmentation_iota {K V : Type*} [CommRing K] [LieRing V] [LieAlgebra K V] (x : V) :
    augmentation (UniversalEnvelopingAlgebra.ι K x) = 0 := by simp [augmentation]

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Quotient the upper Borel by its positive-root radical, as a Lie map. -/
def borelCartan : bPos H Δ →ₗ⁅K⁆ H where
  __ := BGG.Lie.Triangular.cartanProjection (generatorBasis H Δ)
  map_lie' {x y} := by
    let := (generatorBasis H Δ).isLieAbelian_cartan
    change BGG.Lie.Triangular.cartanProjection (generatorBasis H Δ) ⁅x,y⁆ = _
    rw [BGG.Lie.Triangular.cartanProjection_eq_zero _
      (BGG.Lie.Triangular.borel_lie_mem_nPos _ x y)]
    exact (trivial_lie_zero H H _ _).symm

@[simp] theorem borelCartan_cartan (h : H) :
    borelCartan H Δ (BGG.Lie.Triangular.cartanToBorel (generatorBasis H Δ) h) = h := by
  have he : BGG.Lie.Triangular.cartanToBorel (generatorBasis H Δ) h =
      BGG.Lie.Triangular.borelEquiv (generatorBasis H Δ) (h,0) := by
    apply Subtype.ext
    simp [BGG.Lie.Triangular.cartanToBorel]
    rfl
  rw [he]
  exact BGG.Lie.Triangular.cartanProjection_borelEquiv _ _ _

@[simp] theorem borelCartan_positive (y : nPos H Δ) :
    borelCartan H Δ (BGG.Lie.Triangular.positiveToBorel (generatorBasis H Δ) y) = 0 :=
  BGG.Lie.Triangular.cartanProjection_eq_zero _ y.property

/-- The upper-Borel enveloping quotient onto the Cartan enveloping algebra. -/
def borelCartanEnveloping :
    UniversalEnvelopingAlgebra K (bPos H Δ) →ₐ[K] UniversalEnvelopingAlgebra K H :=
  envelopingMap (borelCartan H Δ)

/-- The PBW Cartan projection, obtained from the actual root-theoretic factorization. -/
def harishChandraProjection : UniversalEnvelopingAlgebra K L →ₗ[K] UniversalEnvelopingAlgebra K H :=
  PBWProjection.projection augmentation (borelCartanEnveloping H Δ) (negativeBorelPBWEquiv H Δ)

@[simp] theorem harishChandraProjection_factor
    (x : UniversalEnvelopingAlgebra K (nNeg H Δ))
    (y : UniversalEnvelopingAlgebra K (bPos H Δ)) :
    harishChandraProjection H Δ (envelopingMap (nNeg H Δ).incl x * envelopingMap (bPos H Δ).incl y) =
      augmentation x • borelCartanEnveloping H Δ y :=
  PBWProjection.projection_factor _ _ _ _ _ (negativeBorelPBWEquiv_tmul H Δ) x y

@[simp] theorem harishChandraProjection_one : harishChandraProjection H Δ 1 = 1 :=
  PBWProjection.projection_one _ _ _ _ _ (negativeBorelPBWEquiv_tmul H Δ)

/-- Multiplicativity holds whenever the left factor is central. -/
theorem harishChandraProjection_mul_of_central
    {z : UniversalEnvelopingAlgebra K L} (hz : z ∈ Subalgebra.center K (UniversalEnvelopingAlgebra K L))
    (a : UniversalEnvelopingAlgebra K L) :
    harishChandraProjection H Δ (z*a) = harishChandraProjection H Δ z * harishChandraProjection H Δ a :=
  PBWProjection.projection_mul_of_central _ _ _ _ _ (negativeBorelPBWEquiv_tmul H Δ)
    (Subalgebra.mem_center_iff.mp hz) a

/-- The unshifted Harish-Chandra algebra homomorphism, proved by PBW. -/
def harishChandraHom :
    Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] UniversalEnvelopingAlgebra K H :=
  PBWProjection.centerHom _ _ augmentation (borelCartanEnveloping H Δ)
    (negativeBorelPBWEquiv H Δ) (negativeBorelPBWEquiv_tmul H Δ)

@[simp] theorem harishChandraHom_apply (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    harishChandraHom H Δ z = harishChandraProjection H Δ z := rfl

end BGG.Center
namespace BGG.Center
open Module TensorProduct LieAlgebra.IsKilling
open BGG.Lie.RootTriangular BGG.PBW BGG.Enveloping
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Naturality of the enveloping functor, expressed without new typeclass actions. -/
theorem envelopingMap_comp_apply {K V W Z : Type*} [CommRing K]
    [LieRing V] [LieAlgebra K V] [LieRing W] [LieAlgebra K W] [LieRing Z] [LieAlgebra K Z]
    (f : V →ₗ⁅K⁆ W) (g : W →ₗ⁅K⁆ Z) (u : UniversalEnvelopingAlgebra K V) :
    envelopingMap g (envelopingMap f u) = envelopingMap (g.comp f) u := by
  induction u using BGG.enveloping_induction with
  | hscalar r => simp only [AlgHom.commutes]
  | hlie x => simp only [envelopingMap_iota, LieHom.comp_apply]
  | hmul a b ha hb => simp only [map_mul, ha, hb]
  | hadd a b ha hb => simp only [map_add, ha, hb]

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

@[simp] theorem borelCartanEnveloping_cartan (h : UniversalEnvelopingAlgebra K H) :
    borelCartanEnveloping H Δ
      (envelopingMap (BGG.Lie.Triangular.cartanToBorel (generatorBasis H Δ)) h) = h := by
  induction h using BGG.enveloping_induction with
  | hscalar r => simp only [AlgHom.commutes]
  | hlie x =>
    change envelopingMap (borelCartan H Δ) _ = _
    rw [envelopingMap_iota, envelopingMap_iota, borelCartan_cartan]
  | hmul a b ha hb => simp only [map_mul, ha, hb]
  | hadd a b ha hb => simp only [map_add, ha, hb]

@[simp] theorem borelCartanEnveloping_positive (y : UniversalEnvelopingAlgebra K (nPos H Δ)) :
    borelCartanEnveloping H Δ
      (envelopingMap (BGG.Lie.Triangular.positiveToBorel (generatorBasis H Δ)) y) =
        algebraMap K (UniversalEnvelopingAlgebra K H) (augmentation y) := by
  induction y using BGG.enveloping_induction with
  | hscalar r => simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  | hlie x =>
    change envelopingMap (borelCartan H Δ) _ = _
    rw [envelopingMap_iota, envelopingMap_iota, borelCartan_positive, map_zero,
      augmentation_iota, map_zero]
  | hmul a b ha hb => simp only [map_mul, ha, hb]
  | hadd a b ha hb => simp only [map_add, ha, hb]

@[simp] theorem envelopingBorel_cartan (h : UniversalEnvelopingAlgebra K H) :
    envelopingMap (bPos H Δ).incl
      (envelopingMap (BGG.Lie.Triangular.cartanToBorel (generatorBasis H Δ)) h) =
        envelopingMap H.incl h := by
  rw [envelopingMap_comp_apply]
  rfl

@[simp] theorem envelopingBorel_positive (y : UniversalEnvelopingAlgebra K (nPos H Δ)) :
    envelopingMap (bPos H Δ).incl
      (envelopingMap (BGG.Lie.Triangular.positiveToBorel (generatorBasis H Δ)) y) =
        envelopingMap (nPos H Δ).incl y := by
  rw [envelopingMap_comp_apply]
  rfl

/-- The Cartan projection is a genuine retraction of the Cartan enveloping inclusion. -/
@[simp] theorem harishChandraProjection_cartan (h : UniversalEnvelopingAlgebra K H) :
    harishChandraProjection H Δ (envelopingMap H.incl h) = h := by
  simpa using harishChandraProjection_factor H Δ 1
    (envelopingMap (BGG.Lie.Triangular.cartanToBorel (generatorBasis H Δ)) h)

/-- On the three actual PBW factors the projection augments both root factors. -/
theorem harishChandraProjection_triangular
    (x : UniversalEnvelopingAlgebra K (nNeg H Δ)) (h : UniversalEnvelopingAlgebra K H)
    (y : UniversalEnvelopingAlgebra K (nPos H Δ)) :
    harishChandraProjection H Δ
      (envelopingMap (nNeg H Δ).incl x * envelopingMap H.incl h * envelopingMap (nPos H Δ).incl y) =
        augmentation x • (augmentation y • h) := by
  have ht := harishChandraProjection_factor H Δ x
    (envelopingMap (BGG.Lie.Triangular.cartanToBorel (generatorBasis H Δ)) h *
      envelopingMap (BGG.Lie.Triangular.positiveToBorel (generatorBasis H Δ)) y)
  simpa only [map_mul, envelopingBorel_cartan, envelopingBorel_positive,
    borelCartanEnveloping_cartan, borelCartanEnveloping_positive,
    ← mul_assoc, ← Algebra.smul_def, ← (Algebra.commutes (augmentation y) h)] using ht

end BGG.Center

namespace BGG.Center
open LieAlgebra.IsKilling
open BGG.Lie.RootTriangular BGG.PBW
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

/-- A Cartan weight is a Lie character because this actual Cartan is abelian. -/
def cartanLieCharacter : H →ₗ⁅K⁆ K where
  __ := μ
  map_lie' {x y} := by
    let := (generatorBasis H Δ).isLieAbelian_cartan
    change μ ⁅x,y⁆ = ⁅μ x,μ y⁆
    rw [trivial_lie_zero H H, map_zero]
    simp [Ring.lie_def, mul_comm]

/-- Evaluate Cartan enveloping elements at a weight. -/
def cartanEvaluation : UniversalEnvelopingAlgebra K H →ₐ[K] K :=
  UniversalEnvelopingAlgebra.lift K (cartanLieCharacter H Δ μ)

@[simp] theorem cartanEvaluation_iota (h : H) :
    cartanEvaluation H Δ μ (UniversalEnvelopingAlgebra.ι K h) = μ h := by
  change UniversalEnvelopingAlgebra.lift K (cartanLieCharacter H Δ μ)
    (UniversalEnvelopingAlgebra.ι K h) = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- The central character associated to the highest weight μ. -/
def centralCharacter : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K :=
  (cartanEvaluation H Δ μ).comp (harishChandraHom H Δ)

@[simp] theorem centralCharacter_apply (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    centralCharacter H Δ μ z = cartanEvaluation H Δ μ (harishChandraProjection H Δ z) := rfl

end BGG.Center

