import BGG.Verma.TensorInductionPBW
import BGG.CategoryO.StandardFiltrationTransport
import Mathlib.LinearAlgebra.Isomorphisms

/-! Actual induced submodule chains and their actual successive quotients. -/
noncomputable section
namespace BGG.Induction
open scoped TensorProduct
variable {K A B C V W : Type*} [CommRing K] [Ring A] [Ring B] [Ring C]
  [Algebra K A] [Algebra K B] [Algebra K C]
  [AddCommGroup V] [Module K V] [Module B V] [IsScalarTower K B V]
  [AddCommGroup W] [Module K W] [Module B W] [IsScalarTower K B W]

/-- Induction transports an actual isomorphism of modules over the source algebra. -/
def mapEquiv (f : B →ₐ[K] A) (e : V ≃ₗ[B] W) :
    Space (V := V) f ≃ₗ[A] Space (V := W) f := by
  apply LinearEquiv.ofLinearMap (map f e.toLinearMap) (map f e.symm.toLinearMap)
  · apply hom_ext
    intro w
    change tensor f 1 (e (e.symm w)) = tensor f 1 w
    rw [e.apply_symm_apply]
  · apply hom_ext
    intro v
    change tensor f 1 (e.symm (e v)) = tensor f 1 v
    rw [e.symm_apply_apply]

/-- The actual image of an induced inclusion inside the induced ambient module. -/
def image (f : B →ₐ[K] A) (P : Submodule B V) : Submodule A (Space (V := V) f) :=
  (map f P.subtype).range

theorem image_inclusion_comp (f : B →ₐ[K] A) {P Q : Submodule B V} (hPQ : P ≤ Q) :
    (map f Q.subtype).comp (map f (Submodule.inclusion hPQ)) = map f P.subtype := by
  rw [← map_comp]
  congr 1

theorem image_mono (f : B →ₐ[K] A) : Monotone (image (V := V) f) := by
  intro P Q hPQ x hx
  obtain ⟨y,rfl⟩ := hx
  refine ⟨map f (Submodule.inclusion hPQ) y, ?_⟩
  exact LinearMap.congr_fun (image_inclusion_comp f hPQ) y

@[simp] theorem image_bot (f : B →ₐ[K] A) :
    image (V := V) f ⊥ = ⊥ := by
  apply LinearMap.range_eq_bot.mpr
  apply hom_ext
  intro v
  have hv : v = 0 := Subsingleton.elim _ _
  rw [hv]
  simp [map_tensor, tensor]

@[simp] theorem image_top (f : B →ₐ[K] A) :
    image (V := V) f ⊤ = ⊤ :=
  LinearMap.range_eq_top.mpr (map_surjective f (⊤ : Submodule B V).subtype
    (fun v => ⟨⟨v,trivial⟩,rfl⟩))

variable (e : C →ₐ[K] A) (f : B →ₐ[K] A)
  (E : C ⊗[K] B ≃ₗ[K] A) (hE : ∀ c b, E (c ⊗ₜ[K] b) = e c * f b)
  [Module.Flat K C]

/-- PBW injectivity identifies an induced submodule with its actual image. -/
def imageEquiv (P : Submodule B V) :
    Space (V := P) f ≃ₗ[A] image f P :=
  LinearEquiv.ofInjective (map f P.subtype)
    (map_injective e f E hE P.subtype (Submodule.injective_subtype P))

@[simp] theorem imageEquiv_apply (P : Submodule B V) (x : Space (V := P) f) :
    (imageEquiv e f E hE P x).val = map f P.subtype x := rfl

theorem imageEquiv_symm_val (P : Submodule B V) (x : image f P) :
    map f P.subtype ((imageEquiv e f E hE P).symm x) = x.val :=
  congrArg Subtype.val ((imageEquiv e f E hE P).apply_symm_apply x)

/-- The actual quotient map on an induced step, expressed on its image. -/
def factorMap (P Q : Submodule B V) :
    image f Q →ₗ[A] Space (V := Q ⧸ P.comap Q.subtype) f :=
  (map f (P.comap Q.subtype).mkQ).comp (imageEquiv e f E hE Q).symm.toLinearMap

theorem factorMap_surjective (P Q : Submodule B V) :
    Function.Surjective (factorMap e f E hE P Q) :=
  (map_surjective f (P.comap Q.subtype).mkQ (P.comap Q.subtype).mkQ_surjective).comp
    (imageEquiv e f E hE Q).symm.surjective

theorem inclusion_quotient_exact {P Q : Submodule B V} (hPQ : P ≤ Q) :
    Function.Exact (Submodule.inclusion hPQ) (P.comap Q.subtype).mkQ := by
  intro x
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hx
    exact ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩
  · rintro ⟨y,rfl⟩
    exact y.property

/-- Exact induction identifies the kernel with the preceding actual induced step. -/
theorem factorMap_ker (P Q : Submodule B V) (hPQ : P ≤ Q) :
    (factorMap e f E hE P Q).ker =
      (image f P).comap (image f Q).subtype := by
  have hex := map_exact e f E hE (Submodule.inclusion hPQ) (P.comap Q.subtype).mkQ
    (inclusion_quotient_exact hPQ)
  ext x
  change map f (P.comap Q.subtype).mkQ ((imageEquiv e f E hE Q).symm x) = 0 ↔
    x.val ∈ image f P
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (hex _).mp hx
    refine ⟨y,?_⟩
    calc
      map f P.subtype y =
          map f Q.subtype (map f (Submodule.inclusion hPQ) y) :=
        (LinearMap.congr_fun (image_inclusion_comp f hPQ) y).symm
      _ = map f Q.subtype ((imageEquiv e f E hE Q).symm x) := congrArg _ hy
      _ = x.val := imageEquiv_symm_val e f E hE Q x
  · rintro ⟨y,hy⟩
    apply (hex _).mpr
    refine ⟨y,?_⟩
    apply map_injective e f E hE Q.subtype (Submodule.injective_subtype Q)
    calc
      map f Q.subtype (map f (Submodule.inclusion hPQ) y) = map f P.subtype y :=
        LinearMap.congr_fun (image_inclusion_comp f hPQ) y
      _ = x.val := hy
      _ = map f Q.subtype ((imageEquiv e f E hE Q).symm x) :=
        (imageEquiv_symm_val e f E hE Q x).symm

/-- Every actual successive quotient is the induction of the original quotient. -/
def factorEquiv (P Q : Submodule B V) (hPQ : P ≤ Q) :
    ((image f Q) ⧸ (image f P).comap (image f Q).subtype) ≃ₗ[A]
      Space (V := Q ⧸ P.comap Q.subtype) f :=
  (Submodule.quotEquivOfEq _ _ (factorMap_ker e f E hE P Q hPQ).symm).trans
    ((factorMap e f E hE P Q).quotKerEquivOfSurjective (factorMap_surjective e f E hE P Q))
end BGG.Induction

namespace BGG.StandardFiltration
open scoped TensorProduct
variable {K A B C V Λ : Type*} [CommRing K] [Ring A] [Ring B] [Ring C]
  [Algebra K A] [Algebra K B] [Algebra K C]
  [AddCommGroup V] [Module K V] [Module B V] [IsScalarTower K B V]
  {Δ : Λ → Type*} [∀ wt, AddCommGroup (Δ wt)] [∀ wt, Module K (Δ wt)]
  [∀ wt, Module B (Δ wt)] [∀ wt, IsScalarTower K B (Δ wt)]
  [Module.Flat K C]

/-- Flat PBW induction produces an actual standard flag with the same labels. -/
def induce (F : BGG.StandardFiltration (A := B) Δ V)
    (e : C →ₐ[K] A) (f : B →ₐ[K] A) (E : C ⊗[K] B ≃ₗ[K] A)
    (hE : ∀ c b, E (c ⊗ₜ[K] b) = e c * f b) :
    BGG.StandardFiltration (A := A) (fun wt => Induction.Space (V := Δ wt) f)
      (Induction.Space (V := V) f) where
  length := F.length
  step n := Induction.image f (F.step n)
  monotone := (Induction.image_mono f).comp F.monotone
  zero := by rw [F.zero, Induction.image_bot]
  exhaustive := by rw [F.exhaustive, Induction.image_top]
  label := F.label
  factor i := (Induction.factorEquiv e f E hE (F.step i.val) (F.step (i.val+1))
    (F.step_le_successor i.val)).trans (Induction.mapEquiv f (F.factor i))

@[simp] theorem induce_length (F : BGG.StandardFiltration (A := B) Δ V)
    (e : C →ₐ[K] A) (f : B →ₐ[K] A) (E : C ⊗[K] B ≃ₗ[K] A)
    (hE : ∀ c b, E (c ⊗ₜ[K] b) = e c * f b) :
    (F.induce e f E hE).length = F.length := rfl

@[simp] theorem induce_multiplicity (F : BGG.StandardFiltration (A := B) Δ V)
    (e : C →ₐ[K] A) (f : B →ₐ[K] A) (E : C ⊗[K] B ≃ₗ[K] A)
    (hE : ∀ c b, E (c ⊗ₜ[K] b) = e c * f b) (wt : Λ) :
    (F.induce e f E hE).multiplicity wt = F.multiplicity wt := rfl
end BGG.StandardFiltration
