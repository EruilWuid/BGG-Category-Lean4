import BGG.Jantzen.CoefficientInduction

/-! Specialization maps of actual coefficient induction, including exactness. -/
noncomputable section
namespace BGG.Jantzen.CoefficientInduction
open scoped TensorProduct
variable {K U B C A D : Type*} [CommRing K] [Ring U] [Ring B] [Ring C]
  [CommRing A] [CommRing D] [Algebra K U] [Algebra K B] [Algebra K C]
  [Algebra K A] [Algebra K D]
variable (e : C →ₐ[K] U) (f : B →ₐ[K] U) (E : C ⊗[K] B ≃ₗ[K] U)
  (hE : ∀ c b, E (c ⊗ₜ[K] b) = e c * f b)
  (χ : B →ₐ[K] A) (ψ : B →ₐ[K] D) (η : A →ₐ[K] D) (hη : η.comp χ = ψ)

/-- A compatible coefficient specialization is a map of inducing B-modules. -/
def coefficientHom :
    letI := coefficientModule χ
    letI := coefficientModule ψ
    A →ₗ[B] D := by
  letI := coefficientModule χ
  letI := coefficientModule ψ
  exact { toFun := η
          map_add' := η.map_add
          map_smul' := fun b a => by
            change η (χ b * a) = ψ b * η a
            rw [map_mul, show η (χ b) = ψ b from DFunLike.congr_fun hη b] }

/-- Specialization is induced from the actual coefficient homomorphism. -/
def specialize : Space f χ →ₗ[U] Space f ψ := by
  letI := coefficientModule χ
  letI := coefficientModule ψ
  letI := coefficientScalarTower χ
  letI := coefficientScalarTower ψ
  exact Induction.map f (coefficientHom χ ψ η hη)

@[simp] theorem specialize_tensor (u : U) (a : A) :
    specialize f χ ψ η hη (tensor f χ u a) = tensor f ψ u (η a) := rfl

theorem specialize_surjective (h : Function.Surjective η) :
    Function.Surjective (specialize f χ ψ η hη) := by
  letI := coefficientModule χ
  letI := coefficientModule ψ
  letI := coefficientScalarTower χ
  letI := coefficientScalarTower ψ
  exact Induction.map_surjective f (coefficientHom χ ψ η hη) h

include e E hE in
/-- Tensor exactness proves the complete specialization kernel. -/
theorem specialize_exact [Module.Flat K C] (t : A)
    (hex : Function.Exact (fun a : A => t * a) η) :
    Function.Exact (coefficientMap f χ t) (specialize f χ ψ η hη) := by
  letI := coefficientModule χ
  letI := coefficientModule ψ
  letI := coefficientScalarTower χ
  letI := coefficientScalarTower ψ
  exact Induction.map_exact e f E hE (coefficientMul χ t) (coefficientHom χ ψ η hη) hex

/-- The kernel consists precisely of coefficient multiples, in the actual module. -/
theorem specialize_eq_zero_iff [Module.Flat K C] (t : A)
    (hex : Function.Exact (fun a : A => t * a) η) (x : Space f χ) :
    letI := coefficientAction e f E hE χ
    specialize f χ ψ η hη x = 0 ↔ ∃ y, t • y = x := by
  letI := coefficientAction e f E hE χ
  simpa only [coefficient_smul, Set.mem_range] using specialize_exact e f E hE χ ψ η hη t hex x

end BGG.Jantzen.CoefficientInduction


