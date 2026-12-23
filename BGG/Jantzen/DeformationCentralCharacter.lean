import BGG.Jantzen.DeformationForm

/-! The actual Harish--Chandra character on the coefficient-valued deformation.
The coefficient ring is arbitrary, so this also applies modulo the parameter square. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling MulOpposite BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L A : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  [CommRing A] [Algebra K A] (μ : H →ₗ[K] K) (t : A)
local notation "U" => UniversalEnvelopingAlgebra K L

/-- The empty PBW word is the actual highest generator over the coefficient ring. -/
@[simp] theorem monomialBasis_empty :
    monomialBasis H Δ μ t (Verma.emptyWord H Δ) = generator H Δ μ t := by
  rw [monomialBasis_apply]
  simp [Verma.emptyWord, negativeWord]

/-- The deformed highest-weight space is a single coefficient line, even over a ring. -/
theorem highestWeightSpace_eq_span :
    weightSpace H Δ μ t 0 = Submodule.span A {generator H Δ μ t} := by
  classical
  rw [weightSpace_eq_span]
  have he : {w : PBW.OrderedWord (finrank K (nNeg H Δ)) |
      negativeWordWeight H Δ w.val = 0} = {Verma.emptyWord H Δ} := by
    ext w
    have hh := Verma.monomialWeight_eq_highest_iff H Δ μ w
    simpa only [Verma.monomialWeight, add_eq_left, Set.mem_setOf_eq,
      Set.mem_singleton_iff] using hh
  rw [he, Set.image_singleton, monomialBasis_empty]

/-- The center preserves the actual highest coefficient line. -/
theorem central_smul_generator_mem_highestWeight
    (z : Subalgebra.center K U) :
    z.val • generator H Δ μ t ∈ weightSpace H Δ μ t 0 := by
  intro h
  change UniversalEnvelopingAlgebra.ι K (h : L) • (z.val • generator H Δ μ t) = _
  rw [← mul_smul, Subalgebra.mem_center_iff.mp z.property, mul_smul,
    cartan_generator, smul_comm]
  simp

/-- Pairing with the highest generator evaluates the actual HC projection. -/
theorem form_generator_smul_generator (u : U) :
    form H Δ μ t (generator H Δ μ t) (u • generator H Δ μ t) =
      cartanEvaluation H Δ μ t (Center.harishChandraProjection H Δ u) := by
  rw [generator, tensor, CoefficientInduction.enveloping_smul_tensor, mul_one]
  change form H Δ μ t (tensor H Δ μ t 1 1) (tensor H Δ μ t u 1) = _
  rw [form_tensor, mul_one, one_mul]
  change cartanEvaluation H Δ μ t
    (Center.harishChandraProjection H Δ (unop ((Chevalley.rootAntiInvolution H Δ).envelopingHom 1) * u)) = _
  simp

/-- Actual central action on the generator, with no assumed scalar-action formula. -/
theorem central_smul_generator (z : Subalgebra.center K U) :
    z.val • generator H Δ μ t =
      cartanEvaluation H Δ μ t (Center.harishChandraProjection H Δ z.val) • generator H Δ μ t := by
  have hz := central_smul_generator_mem_highestWeight H Δ μ t z
  rw [highestWeightSpace_eq_span, Submodule.mem_span_singleton] at hz
  obtain ⟨c,hc⟩ := hz
  have he := congrArg (form H Δ μ t (generator H Δ μ t)) hc
  rw [map_smul, form_generator, smul_eq_mul, mul_one, form_generator_smul_generator] at he
  exact hc.symm.trans (by rw [he])

/-- Every vector in the actual deformation has the same deformed HC character. -/
theorem central_smul (z : Subalgebra.center K U) (x : Space H Δ μ t) :
    z.val • x = cartanEvaluation H Δ μ t (Center.harishChandraProjection H Δ z.val) • x := by
  let F : Space H Δ μ t →ₗ[A] Space H Δ μ t :=
    { toFun := fun v => z.val • v
      map_add' := smul_add z.val
      map_smul' := fun r v => smul_comm z.val r v }
  let G : Space H Δ μ t →ₗ[A] Space H Δ μ t :=
    cartanEvaluation H Δ μ t (Center.harishChandraProjection H Δ z.val) • LinearMap.id
  have he : F = G := by
    apply (monomialBasis H Δ μ t).ext
    intro w
    change z.val • monomialBasis H Δ μ t w =
      cartanEvaluation H Δ μ t (Center.harishChandraProjection H Δ z.val) • monomialBasis H Δ μ t w
    rw [monomialBasis_apply, ← mul_smul, ← Subalgebra.mem_center_iff.mp z.property,
      mul_smul, central_smul_generator, smul_comm]
  exact LinearMap.congr_fun he x

end BGG.Jantzen.Deformation
