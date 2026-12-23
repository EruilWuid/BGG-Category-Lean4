import BGG.Verma.TensorInduction
import BGG.Enveloping.TensorAction

noncomputable section
namespace BGG.Induction
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

section Universal
variable {K A B V W : Type*} [CommRing K] [Ring A] [Ring B]
  [Algebra K A] [Algebra K B] [AddCommGroup V] [Module K V]
  [Module B V] [IsScalarTower K B V]
  [AddCommGroup W] [Module K W] [Module A W] [IsScalarTower K A W]
  [SMulCommClass A K W]

/-- The generating copy of the inducing module. -/
def unit (f : B →ₐ[K] A) : V →ₗ[K] Space (V := V) f :=
  ((relations (V := V) f).mkQ.restrictScalars K).comp
    (TensorProduct.mk K A V 1)

@[simp] theorem unit_apply (f : B →ₐ[K] A) (v : V) :
    unit f v = tensor f 1 v := rfl

/-- The universal map out of an actual balanced induced module. -/
def universal (f : B →ₐ[K] A) (j : V →ₗ[K] W)
    (hj : ∀ b v, j (b • v) = f b • j v) : Space (V := V) f →ₗ[A] W :=
  lift f (TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a => (Algebra.lsmul K K W a).comp j
      map_add' := by intros; ext v; simp
      map_smul' := by intros; ext v; simp [mul_smul] }) (by
    intro a b v
    change (a * f b) • j v = a • j (b • v)
    rw [hj, mul_smul])

@[simp] theorem universal_tensor (f : B →ₐ[K] A) (j : V →ₗ[K] W)
    (hj : ∀ b v, j (b • v) = f b • j v) (a : A) (v : V) :
    universal f j hj (tensor f a v) = a • j v := rfl

@[simp] theorem universal_unit (f : B →ₐ[K] A) (j : V →ₗ[K] W)
    (hj : ∀ b v, j (b • v) = f b • j v) (v : V) :
    universal f j hj (unit f v) = j v := by simp
end Universal

section Equivariance
variable {K L B V W : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [LieRing B] [LieAlgebra K B]
  [AddCommGroup V] [Module K V]
  [Module (UniversalEnvelopingAlgebra K B) V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K B) V]
  [AddCommGroup W] [Module K W]
  [Module (UniversalEnvelopingAlgebra K L) W]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) W]

theorem equivariant_of_iota (f : B →ₗ⁅K⁆ L) (j : V →ₗ[K] W)
    (hj : ∀ x v, j (UniversalEnvelopingAlgebra.ι K x • v) =
      UniversalEnvelopingAlgebra.ι K (f x) • j v) :
    ∀ b v, j (b • v) = PBW.envelopingMap f b • j v := by
  intro b
  apply enveloping_induction (C := fun b => ∀ v, j (b • v) = PBW.envelopingMap f b • j v)
  · intro r v
    simp only [AlgHom.commutes, algebraMap_smul, map_smul]
  · intro x v
    simpa only [PBW.envelopingMap_iota] using hj x v
  · intro a b ha hb v
    rw [mul_smul, ha, hb, map_mul, mul_smul]
  · intro a b ha hb v
    rw [add_smul, map_add, ha, hb, map_add, add_smul]

/-- Lie equivariance extends uniquely to enveloping-algebra equivariance. -/
def linearOfIota {M N : Type*} [AddCommGroup M] [Module K M]
    [Module (UniversalEnvelopingAlgebra K L) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
    (p : M →ₗ[K] N)
    (hp : ∀ (x : L) m, p (UniversalEnvelopingAlgebra.ι K x • m) =
      UniversalEnvelopingAlgebra.ι K x • p m) :
    M →ₗ[UniversalEnvelopingAlgebra K L] N where
  __ := p.toAddHom
  map_smul' a m := by
    change p (a • m) = a • p m
    have h : ∀ a : UniversalEnvelopingAlgebra K L, ∀ m, p (a • m) = a • p m := by
      intro a
      apply enveloping_induction (C := fun a => ∀ m, p (a • m) = a • p m)
      · intro r m; simp only [algebraMap_smul, map_smul]
      · exact hp
      · intro a b ha hb m; rw [mul_smul, ha, hb, mul_smul]
      · intro a b ha hb m; rw [add_smul, map_add, ha, hb, add_smul]
    exact h a m
end Equivariance
end BGG.Induction




