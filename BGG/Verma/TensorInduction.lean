import BGG.Enveloping.PBW.Blocks
import Mathlib.LinearAlgebra.Quotient.Basic

/-! General induction as an actual quotient, not a character identity. -/
noncomputable section
namespace BGG.Induction
open scoped TensorProduct
variable {K A B V : Type*} [CommRing K] [Ring A] [Ring B]
  [Algebra K A] [Algebra K B] [AddCommGroup V] [Module K V]
  [Module B V] [IsScalarTower K B V]

/-- The balancing relations for extension of scalars along an algebra map. -/
def relations (f : B →ₐ[K] A) : Submodule A (A ⊗[K] V) :=
  Submodule.span A (Set.range fun p : A × B × V =>
    (p.1 * f p.2.1) ⊗ₜ[K] p.2.2 - p.1 ⊗ₜ[K] (p.2.1 • p.2.2))

/-- The module induced from `B` to `A`. -/
abbrev Space (f : B →ₐ[K] A) := (A ⊗[K] V) ⧸ relations (V := V) f

def tensor (f : B →ₐ[K] A) (a : A) (v : V) : Space (V := V) f :=
  Submodule.Quotient.mk (a ⊗ₜ[K] v)

theorem tensor_balance (f : B →ₐ[K] A) (a : A) (b : B) (v : V) :
    tensor f (a * f b) v = tensor f a (b • v) := by
  unfold tensor
  rw [Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨(a, b, v), rfl⟩

theorem smul_tensor (f : B →ₐ[K] A) (c a : A) (v : V) :
    c • tensor f a v = tensor f (c * a) v := by
  change Submodule.Quotient.mk (c • (a ⊗ₜ[K] v)) = _
  rw [TensorProduct.smul_tmul']
  rfl

/-- Universal descent of an `A`-linear map satisfying the balancing equations. -/
def lift {W : Type*} [AddCommGroup W] [Module A W]
    (f : B →ₐ[K] A) (g : (A ⊗[K] V) →ₗ[A] W)
    (h : ∀ a b v, g ((a * f b) ⊗ₜ[K] v) = g (a ⊗ₜ[K] (b • v))) :
    Space (V := V) f →ₗ[A] W :=
  (relations f).liftQ g (by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, b, v⟩, rfl⟩
    change g (_ - _) = 0
    rw [map_sub, h, sub_self])

@[simp] theorem lift_tensor {W : Type*} [AddCommGroup W] [Module A W]
    (f : B →ₐ[K] A) (g : (A ⊗[K] V) →ₗ[A] W)
    (h : ∀ a b v, g ((a * f b) ⊗ₜ[K] v) = g (a ⊗ₜ[K] (b • v)))
    (a : A) (v : V) : lift f g h (tensor f a v) = g (a ⊗ₜ[K] v) := rfl

@[ext] theorem hom_ext {W : Type*} [AddCommGroup W] [Module A W]
    {f : B →ₐ[K] A} {g h : Space (V := V) f →ₗ[A] W}
    (he : ∀ v, g (tensor f 1 v) = h (tensor f 1 v)) : g = h := by
  apply LinearMap.ext
  intro x
  obtain ⟨t, rfl⟩ := (relations (V := V) f).mkQ_surjective x
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    change g (tensor f a v) = h (tensor f a v)
    have ht : tensor f a v = a • tensor f 1 v := by rw [smul_tensor, mul_one]
    rw [ht, map_smul, map_smul, he]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

variable {W : Type*} [AddCommGroup W] [Module K W]
  [Module B W] [IsScalarTower K B W]

/-- Induction carries actual module maps to actual module maps. -/
def map (f : B →ₐ[K] A) (g : V →ₗ[B] W) :
    Space (V := V) f →ₗ[A] Space (V := W) f :=
  lift f ((relations (V := W) f).mkQ.comp
    (TensorProduct.AlgebraTensorModule.map LinearMap.id (g.restrictScalars K))) (by
      intro a b v
      change tensor f (a * f b) (g v) = tensor f a (g (b • v))
      rw [g.map_smul, tensor_balance])

@[simp] theorem map_tensor (f : B →ₐ[K] A) (g : V →ₗ[B] W) (a : A) (v : V) :
    map f g (tensor f a v) = tensor f a (g v) := rfl

/-- Induction is right exact at the level of surjections, without any freeness premise. -/
theorem map_surjective (f : B →ₐ[K] A) (g : V →ₗ[B] W)
    (hg : Function.Surjective g) : Function.Surjective (map f g) := by
  intro x
  obtain ⟨t, rfl⟩ := (relations (V := W) f).mkQ_surjective x
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a w =>
    obtain ⟨v, rfl⟩ := hg w
    exact ⟨tensor f a v, rfl⟩
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by simp only [map_add, hu, hv]⟩

@[simp] theorem map_id (f : B →ₐ[K] A) :
    map f (LinearMap.id : V →ₗ[B] V) = LinearMap.id := by
  apply hom_ext
  intro v
  rfl

variable {Z : Type*} [AddCommGroup Z] [Module K Z]
  [Module B Z] [IsScalarTower K B Z]

@[simp] theorem map_comp (f : B →ₐ[K] A) (g : V →ₗ[B] W) (h : W →ₗ[B] Z) :
    map f (h.comp g) = (map f h).comp (map f g) := by
  apply hom_ext
  intro v
  rfl

section LinearDescent
variable {Q : Type*} [AddCommGroup Q] [Module K Q]

def linearDesc (f : B →ₐ[K] A) (p : (A ⊗[K] V) →ₗ[K] Q)
    (hp : ∀ a b v, p ((a * f b) ⊗ₜ[K] v) = p (a ⊗ₜ[K] (b • v))) :
    Space (V := V) f →ₗ[K] Q :=
  ((relations (V := V) f).restrictScalars K).liftQ p (by
    intro t ht
    have hh : ∀ a : A, p (a • t) = 0 := by
      induction ht using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨⟨c, b, v⟩, rfl⟩ := ht
        intro a
        simp only [smul_sub, TensorProduct.smul_tmul', smul_eq_mul, map_sub]
        rw [← mul_assoc, hp, sub_self]
      | zero => intro a; simp
      | add x y _ _ hx hy => intro a; simp only [smul_add, map_add, hx, hy, add_zero]
      | smul c t _ ht => intro a; simpa only [smul_smul] using ht (a * c)
    simpa only [one_smul, LinearMap.mem_ker] using hh 1)

@[simp] theorem linearDesc_tensor (f : B →ₐ[K] A) (p : (A ⊗[K] V) →ₗ[K] Q)
    (hp : ∀ a b v, p ((a * f b) ⊗ₜ[K] v) = p (a ⊗ₜ[K] (b • v))) (a : A) (v : V) :
    linearDesc f p hp (tensor f a v) = p (a ⊗ₜ[K] v) := rfl
end LinearDescent
end BGG.Induction





