import BGG.Center.DotOrbit

/-! Faithful polynomial coordinates on the enveloping algebra of the Cartan. -/
noncomputable section
namespace BGG.Center
open Module LieAlgebra.IsKilling
open BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

include Δ in
/-- The Cartan enveloping algebra is commutative because the Cartan is abelian. -/
theorem cartanEnveloping_mul_comm (a b : UniversalEnvelopingAlgebra K H) : a*b = b*a := by
    have hι (x y : H) : Commute (UniversalEnvelopingAlgebra.ι K x)
        (UniversalEnvelopingAlgebra.ι K y) := by
      let := (generatorBasis H Δ).isLieAbelian_cartan
      have he := (UniversalEnvelopingAlgebra.ι K).map_lie x y
      rw [trivial_lie_zero H H, map_zero] at he
      exact sub_eq_zero.mp he.symm
    suffices Commute a b from this.eq
    induction a using BGG.enveloping_induction with
    | hscalar r => exact Algebra.commutes r b
    | hlie x =>
      induction b using BGG.enveloping_induction with
      | hscalar r => exact (Algebra.commutes r _).symm
      | hlie y => exact hι x y
      | hmul b c hb hc => exact hb.mul_right hc
      | hadd b c hb hc => exact hb.add_right hc
    | hmul a c ha hc => exact ha.mul_left hc
    | hadd a c ha hc => exact ha.add_left hc

@[instance_reducible] def cartanEnvelopingCommRing : CommRing (UniversalEnvelopingAlgebra K H) :=
  { (inferInstance : Ring (UniversalEnvelopingAlgebra K H)) with
    mul_comm := cartanEnveloping_mul_comm H Δ }

/-- Inverse substitution sending each coordinate to its simple coroot in U(h). -/
def cartanPolynomialInverse : MvPolynomial Δ.support K →ₐ[K] UniversalEnvelopingAlgebra K H :=
  letI := cartanEnvelopingCommRing H Δ
  MvPolynomial.aeval (fun i => UniversalEnvelopingAlgebra.ι K (cartanBasis H Δ i))

@[simp] theorem cartanPolynomialInverse_generator (h : H) :
    cartanPolynomialInverse H Δ (cartanPolynomialGenerator H Δ h) =
      UniversalEnvelopingAlgebra.ι K h := by
  have he : (cartanPolynomialInverse H Δ).toLinearMap.comp (cartanPolynomialGenerator H Δ) =
      (UniversalEnvelopingAlgebra.ι K).toLinearMap := by
    apply (cartanBasis H Δ).ext
    intro i
    change cartanPolynomialInverse H Δ
      ((cartanBasis H Δ).constr K MvPolynomial.X (cartanBasis H Δ i)) = _
    rw [Module.Basis.constr_basis]
    simp [cartanPolynomialInverse]
  exact LinearMap.congr_fun he h

/-- Polynomial coordinates give the actual Cartan enveloping algebra isomorphism. -/
def cartanPolynomialEquiv : UniversalEnvelopingAlgebra K H ≃ₐ[K] MvPolynomial Δ.support K :=
  AlgEquiv.ofAlgHom (cartanPolynomial H Δ) (cartanPolynomialInverse H Δ)
    (by
      ext i : 1
      change cartanPolynomial H Δ (cartanPolynomialInverse H Δ (MvPolynomial.X i)) = MvPolynomial.X i
      rw [show cartanPolynomialInverse H Δ (MvPolynomial.X i) =
        UniversalEnvelopingAlgebra.ι K (cartanBasis H Δ i) by simp [cartanPolynomialInverse]]
      rw [cartanPolynomial_iota]
      exact Module.Basis.constr_basis _ _ _ _)
    (by
      apply UniversalEnvelopingAlgebra.hom_ext
      ext h
      change cartanPolynomialInverse H Δ (cartanPolynomial H Δ (UniversalEnvelopingAlgebra.ι K h)) = _
      rw [cartanPolynomial_iota, cartanPolynomialInverse_generator]
      rfl)

/-- The image of the Harish-Chandra homomorphism lies in dot-invariant polynomials. -/
def dotInvariantPolynomials : Subalgebra K (MvPolynomial Δ.support K) where
  carrier := {p | ∀ i, simpleDotSubstitution H Δ i p = p}
  algebraMap_mem' r i := (simpleDotSubstitution H Δ i).commutes r
  mul_mem' hp hq i := by rw [map_mul, hp i, hq i]
  add_mem' hp hq i := by rw [map_add, hp i, hq i]

/-- Harish-Chandra with its proved invariant target; no bijectivity is asserted here. -/
def harishChandraInvariantHom :
    Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] dotInvariantPolynomials H Δ :=
  ((cartanPolynomial H Δ).comp (harishChandraHom H Δ)).codRestrict _
    (fun z i => centralPolynomial_simpleDotSubstitution H Δ i z)

end BGG.Center





