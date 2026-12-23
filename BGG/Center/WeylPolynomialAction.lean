import BGG.Center.TracePolynomialKilling
import BGG.Center.PowerSpanCoordinates
import BGG.Center.ChevalleyWeights

/-! The ordinary Weyl action on Cartan polynomials transported by Killing duality. -/
noncomputable section
namespace BGG.Center
open Module MvPolynomial LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K I V : Type*} [Field K] [Fintype I] [AddCommGroup V] [Module K V]

/-- Polynomial extension of a linear change of the generator space. -/
def linearPolynomialMap (b : Basis I K V) (f : V →ₗ[K] V) :
    MvPolynomial I K →ₐ[K] MvPolynomial I K :=
  aeval (fun i => b.constr K X (f (b i)))

theorem linearPolynomialMap_generator (b : Basis I K V) (f : V →ₗ[K] V) (v : V) :
    linearPolynomialMap b f (b.constr K X v) = b.constr K X (f v) := by
  have he : (linearPolynomialMap b f).toLinearMap.comp (b.constr K X) =
      (b.constr K X).comp f := by
    apply b.ext
    intro i
    change linearPolynomialMap b f (b.constr K X (b i)) = b.constr K X (f (b i))
    rw [Basis.constr_basis]
    exact aeval_X _ _
  exact LinearMap.congr_fun he v

@[simp] theorem linearPolynomialMap_id (b : Basis I K V) :
    linearPolynomialMap b LinearMap.id = AlgHom.id K (MvPolynomial I K) := by
  ext i : 1
  change aeval (fun j => b.constr K X (LinearMap.id (b j))) (X i) = X i
  rw [aeval_X, LinearMap.id_apply, Basis.constr_basis]

theorem linearPolynomialMap_comp (b : Basis I K V) (f g : V →ₗ[K] V) :
    linearPolynomialMap b (f.comp g) = (linearPolynomialMap b f).comp (linearPolynomialMap b g) := by
  ext i : 1
  simp only [AlgHom.comp_apply, linearPolynomialMap, aeval_X]
  exact (linearPolynomialMap_generator b f (g (b i))).symm

variable {L : Type*} [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The Weyl action transported to Cartan generators through the actual Killing duality. -/
def ordinaryCartanAction (g : simpleReflectionGroup H Δ) : H →ₗ[K] H :=
  (cartanEquivDual H).symm.toLinearMap.comp
    ((RootPairing.Equiv.weightHom (rootSystem H) g.val).toLinearMap.comp
      (cartanEquivDual H).toLinearMap)

theorem ordinaryCartanAction_sharp (g : simpleReflectionGroup H Δ) (μ : H →ₗ[K] K) :
    ordinaryCartanAction H Δ g ((cartanEquivDual H).symm μ) =
      (cartanEquivDual H).symm (g • μ) := by
  simp only [ordinaryCartanAction, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

/-- The ordinary polynomial Weyl action, as a monoid homomorphism suitable for
finite-group averaging. -/
def ordinaryPolynomialAction :
    simpleReflectionGroup H Δ →* Module.End K (MvPolynomial Δ.support K) where
  toFun g := (linearPolynomialMap (cartanBasis H Δ) (ordinaryCartanAction H Δ g)).toLinearMap
  map_one' := by
    have h : ordinaryCartanAction H Δ 1 = LinearMap.id := by
      ext h
      simp [ordinaryCartanAction]
    simp [h]
    rfl
  map_mul' g h := by
    have he : ordinaryCartanAction H Δ (g*h) =
        (ordinaryCartanAction H Δ g).comp (ordinaryCartanAction H Δ h) := by
      ext x
      simp [ordinaryCartanAction, RootPairing.Equiv.weightHom_apply,
        RootPairing.Equiv.weightEquiv_comp_toLin]
    rw [he, linearPolynomialMap_comp]
    rfl

/-- Killing-dual weight linear forms transform by the ordinary action on weights. -/
theorem ordinaryPolynomialAction_weightPolynomial (g : simpleReflectionGroup H Δ)
    (μ : H →ₗ[K] K) :
    ordinaryPolynomialAction H Δ g (weightPolynomial H (cartanBasis H Δ) μ) =
      weightPolynomial H (cartanBasis H Δ) (g • μ) := by
  change linearPolynomialMap (cartanBasis H Δ) (ordinaryCartanAction H Δ g)
    ((cartanBasis H Δ).constr K X ((cartanEquivDual H).symm μ)) = _
  rw [linearPolynomialMap_generator, ordinaryCartanAction_sharp]
  rfl

theorem ordinaryPolynomialAction_weightPolynomial_pow (g : simpleReflectionGroup H Δ)
    (μ : H →ₗ[K] K) (d : ℕ) :
    ordinaryPolynomialAction H Δ g (weightPolynomial H (cartanBasis H Δ) μ ^ d) =
      weightPolynomial H (cartanBasis H Δ) (g • μ) ^ d := by
  change linearPolynomialMap (cartanBasis H Δ) (ordinaryCartanAction H Δ g) (_ ^ d) = _
  rw [map_pow]
  exact congrArg (fun p => p^d) (ordinaryPolynomialAction_weightPolynomial H Δ g μ)

theorem ordinaryPolynomialAction_homogeneous (g : simpleReflectionGroup H Δ)
    {p : MvPolynomial Δ.support K} {d : ℕ} (hp : p.IsHomogeneous d) :
    (ordinaryPolynomialAction H Δ g p).IsHomogeneous d := by
  change (linearPolynomialMap (cartanBasis H Δ) (ordinaryCartanAction H Δ g) p).IsHomogeneous d
  apply algHom_preserves_homogeneous _ (fun i => ?_) hp
  change (aeval (fun j => (cartanBasis H Δ).constr K X (ordinaryCartanAction H Δ g (cartanBasis H Δ j))) (X i)).IsHomogeneous 1
  rw [aeval_X]
  exact basisLinearPolynomial_homogeneous _ _

/-- On a simple reflection, the transported Killing action is the usual Cartan
coreflection. This identifies the averaging action with the linear part of the dot action. -/
theorem ordinaryCartanAction_simpleReflection (i : Δ.support) (h : H) :
    ordinaryCartanAction H Δ
      ⟨RootPairing.Equiv.reflection (rootSystem H) i,
        Subgroup.subset_closure (Set.mem_range_self i)⟩ h =
      h - (rootSystem H).root i h • (rootSystem H).coroot i := by
  change (cartanEquivDual H).symm
    ((rootSystem H).reflection i (cartanEquivDual H h)) = _
  rw [RootPairing.reflection_apply, map_sub, map_smul, LinearEquiv.symm_apply_apply]
  congr 1
  have he : (cartanEquivDual H h) ((rootSystem H).coroot i) =
      2 • (((i : H.root) : LieModule.Weight K H L)
        ((cartanEquivDual H).symm (i : H.root)))⁻¹ • (rootSystem H).root i h := by
    change LieModule.traceForm K H L h (coroot (i : H.root)) = _
    rw [LieModule.traceForm_comm, traceForm_coroot]
    rfl
  change (cartanEquivDual H h) ((rootSystem H).coroot i) • (cartanEquivDual H).symm ((rootSystem H).root i) = _
  rw [he]
  change (2 • (((i : H.root) : LieModule.Weight K H L)
      ((cartanEquivDual H).symm (i : H.root)))⁻¹ • (rootSystem H).root i h) •
      (cartanEquivDual H).symm (i : H.root) =
    (rootSystem H).root i h • coroot (i : H.root)
  simp only [coroot, two_smul, add_smul, smul_add, smul_smul, smul_eq_mul]
  congr 1 <;> congr 1 <;> ring

end BGG.Center









