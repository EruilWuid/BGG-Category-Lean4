import BGG.Verma.TensorInduction
import BGG.Enveloping.Triangular
import Mathlib.RingTheory.Flat.Basic

/-! Freeness of actual induced modules from a PBW factorization. -/
noncomputable section
namespace BGG.Induction
open scoped TensorProduct
variable {K A B C V : Type*} [CommRing K] [Ring A] [Ring B] [Ring C]
  [Algebra K A] [Algebra K B] [Algebra K C]
  [AddCommGroup V] [Module K V] [Module B V] [IsScalarTower K B V]
variable (e : C →ₐ[K] A) (f : B →ₐ[K] A)
  (E : C ⊗[K] B ≃ₗ[K] A)
  (hE : ∀ c b, E (c ⊗ₜ[K] b) = e c * f b)

def pbwContraction : (C ⊗[K] B) ⊗[K] V →ₗ[K] C ⊗[K] V :=
  (TensorProduct.map LinearMap.id (TensorProduct.lift (Algebra.lsmul K K V).toLinearMap)).comp
    (TensorProduct.assoc K C B V).toLinearMap

@[simp] theorem pbwContraction_tmul (c : C) (b : B) (v : V) :
    pbwContraction ((c ⊗ₜ[K] b) ⊗ₜ[K] v) = c ⊗ₜ[K] (b • v) := rfl

def pbwProjection : A ⊗[K] V →ₗ[K] C ⊗[K] V :=
  pbwContraction.comp (TensorProduct.map E.symm.toLinearMap LinearMap.id)

include hE in
theorem pbwProjection_factor (c : C) (b : B) (v : V) :
    pbwProjection E ((e c * f b) ⊗ₜ[K] v) = c ⊗ₜ[K] (b • v) := by
  rw [← hE]
  simp [pbwProjection]

include hE in
theorem pbwProjection_balance (a : A) (b : B) (v : V) :
    pbwProjection E ((a * f b) ⊗ₜ[K] v) = pbwProjection E (a ⊗ₜ[K] (b • v)) := by
  obtain ⟨t, rfl⟩ := E.surjective a
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul c d =>
    rw [hE, mul_assoc, ← map_mul, pbwProjection_factor e f E hE,
      pbwProjection_factor e f E hE, mul_smul]
  | add x y hx hy => simp only [map_add, add_mul, TensorProduct.add_tmul, hx, hy]

def fromPBW : C ⊗[K] V →ₗ[K] Space (V := V) f :=
  ((relations (V := V) f).mkQ.restrictScalars K).comp
    (TensorProduct.map e.toLinearMap LinearMap.id)

@[simp] theorem fromPBW_tmul (c : C) (v : V) :
    fromPBW e f (c ⊗ₜ[K] v) = tensor f (e c) v := rfl

def toPBW : Space (V := V) f →ₗ[K] C ⊗[K] V :=
  linearDesc f (pbwProjection E) (pbwProjection_balance e f E hE)

@[simp] theorem toPBW_tensor (a : A) (v : V) :
    toPBW e f E hE (tensor f a v) = pbwProjection E (a ⊗ₜ[K] v) := rfl

include hE in
theorem toPBW_fromPBW (x : C ⊗[K] V) : toPBW e f E hE (fromPBW e f x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c v =>
    rw [fromPBW_tmul, toPBW_tensor]
    have h := pbwProjection_factor e f E hE c 1 v
    simpa only [map_one, mul_one, one_smul] using h
  | add x y hx hy => simp only [map_add, hx, hy]

include hE in
theorem fromPBW_projection (a : A) (v : V) :
    fromPBW e f (pbwProjection E (a ⊗ₜ[K] v)) = tensor f a v := by
  obtain ⟨t, rfl⟩ := E.surjective a
  induction t using TensorProduct.induction_on with
  | zero => simp [tensor]
  | tmul c b =>
    rw [hE, pbwProjection_factor e f E hE, fromPBW_tmul, tensor_balance]
  | add x y hx hy => simpa only [map_add, TensorProduct.add_tmul, tensor,
      Submodule.Quotient.mk_add] using congrArg₂ (· + ·) hx hy

/-- The PBW factorization makes induction a free tensor product over the ground ring. -/
def pbwEquiv : Space (V := V) f ≃ₗ[K] C ⊗[K] V where
  __ := toPBW e f E hE
  invFun := fromPBW e f
  left_inv x := by
    obtain ⟨t, rfl⟩ := (relations (V := V) f).mkQ_surjective x
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => exact fromPBW_projection e f E hE a v
    | add x y hx hy =>
      change fromPBW e f (toPBW e f E hE ((relations f).mkQ (x + y))) = _
      simp only [map_add]
      exact congrArg₂ (· + ·) hx hy
  right_inv := toPBW_fromPBW e f E hE

variable {W : Type*} [AddCommGroup W] [Module K W] [Module B W]
  [IsScalarTower K B W]

theorem map_fromPBW (g : V →ₗ[B] W) (t : C ⊗[K] V) :
    map f g (fromPBW e f t) =
      fromPBW e f (TensorProduct.map LinearMap.id (g.restrictScalars K) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul c v => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

include hE in
theorem toPBW_map (g : V →ₗ[B] W) (x : Space (V := V) f) :
    toPBW e f E hE (map f g x) =
      TensorProduct.map LinearMap.id (g.restrictScalars K) (toPBW e f E hE x) := by
  obtain ⟨t, rfl⟩ := (pbwEquiv e f E hE).symm.surjective x
  change toPBW e f E hE (map f g (fromPBW e f t)) =
    TensorProduct.map LinearMap.id (g.restrictScalars K) (toPBW e f E hE (fromPBW e f t))
  rw [map_fromPBW, toPBW_fromPBW, toPBW_fromPBW]

include hE in
/-- PBW and flatness of the free factor imply that induction preserves injections. -/
theorem map_injective [Module.Flat K C] (g : V →ₗ[B] W) (hg : Function.Injective g) :
    Function.Injective (map f g) := by
  intro x y h
  apply (pbwEquiv e f E hE).injective
  have ht := congrArg (toPBW e f E hE) h
  rw [toPBW_map, toPBW_map] at ht
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := C)
    (g.restrictScalars K) hg ht

variable {Z : Type*} [AddCommGroup Z] [Module K Z] [Module B Z]
  [IsScalarTower K B Z]

include hE in
/-- Actual induction preserves exact pairs when its PBW factor is flat. -/
theorem map_exact [Module.Flat K C] (g : V →ₗ[B] W) (h : W →ₗ[B] Z)
    (hex : Function.Exact g h) : Function.Exact (map f g) (map f h) := by
  have hext := Module.Flat.lTensor_exact C
    (f := g.restrictScalars K) (g := h.restrictScalars K) hex
  intro y
  constructor
  · intro hy
    have hzero : (h.restrictScalars K).lTensor C (toPBW e f E hE y) = 0 := by
      change TensorProduct.map LinearMap.id (h.restrictScalars K) _ = 0
      rw [← toPBW_map, hy, map_zero]
    obtain ⟨t, ht⟩ := (hext _).mp hzero
    refine ⟨fromPBW e f t, ?_⟩
    apply (pbwEquiv e f E hE).injective
    change toPBW e f E hE (map f g (fromPBW e f t)) = toPBW e f E hE y
    rw [toPBW_map, toPBW_fromPBW]
    exact ht
  · rintro ⟨x, rfl⟩
    apply (pbwEquiv e f E hE).injective
    change toPBW e f E hE (map f h (map f g x)) = toPBW e f E hE 0
    rw [toPBW_map, toPBW_map, map_zero]
    exact hext.apply_apply_eq_zero _

end BGG.Induction





namespace BGG.Induction
open scoped TensorProduct
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
variable {V W Z : Type*}
  [AddCommGroup V] [Module K V] [Module (UniversalEnvelopingAlgebra K (bPos H Δ)) V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K (bPos H Δ)) V]
  [AddCommGroup W] [Module K W] [Module (UniversalEnvelopingAlgebra K (bPos H Δ)) W]
  [IsScalarTower K (UniversalEnvelopingAlgebra K (bPos H Δ)) W]
  [AddCommGroup Z] [Module K Z] [Module (UniversalEnvelopingAlgebra K (bPos H Δ)) Z]
  [IsScalarTower K (UniversalEnvelopingAlgebra K (bPos H Δ)) Z]

/-- General Borel induction, specialized to the actual root-theoretic PBW theorem. -/
def borelPBWEquiv :
    Space (V := V) (PBW.envelopingMap (bPos H Δ).incl) ≃ₗ[K]
      UniversalEnvelopingAlgebra K (nNeg H Δ) ⊗[K] V :=
  pbwEquiv (PBW.envelopingMap (nNeg H Δ).incl) (PBW.envelopingMap (bPos H Δ).incl)
    (Enveloping.negativeBorelPBWEquiv H Δ) (Enveloping.negativeBorelPBWEquiv_tmul H Δ)

theorem borel_map_injective (g : V →ₗ[UniversalEnvelopingAlgebra K (bPos H Δ)] W)
    (hg : Function.Injective g) :
    Function.Injective (map (PBW.envelopingMap (bPos H Δ).incl) g) :=
  map_injective (PBW.envelopingMap (nNeg H Δ).incl) (PBW.envelopingMap (bPos H Δ).incl)
    (Enveloping.negativeBorelPBWEquiv H Δ) (Enveloping.negativeBorelPBWEquiv_tmul H Δ) g hg

theorem borel_map_exact
    (g : V →ₗ[UniversalEnvelopingAlgebra K (bPos H Δ)] W)
    (h : W →ₗ[UniversalEnvelopingAlgebra K (bPos H Δ)] Z)
    (hex : Function.Exact g h) :
    Function.Exact (map (PBW.envelopingMap (bPos H Δ).incl) g)
      (map (PBW.envelopingMap (bPos H Δ).incl) h) :=
  map_exact (PBW.envelopingMap (nNeg H Δ).incl) (PBW.envelopingMap (bPos H Δ).incl)
    (Enveloping.negativeBorelPBWEquiv H Δ) (Enveloping.negativeBorelPBWEquiv_tmul H Δ) g h hex

end BGG.Induction
