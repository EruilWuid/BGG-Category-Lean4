import BGG.Weight.RestrictedDualRealization

/-! Taking the weight-preserving part of a map commutes with compatible weight shifts. -/

noncomputable section

namespace BGG.WeightHomogeneous

variable {K H M N : Type*} [Field K] [LieRing H] [LieAlgebra K H] [LieRing.IsNilpotent H]
  [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]
  [AddCommGroup N] [Module K N] [LieRingModule H N] [LieModule K H N]

local instance : DecidableEq (H →ₗ[K] K) := Classical.decEq _

variable (hM : WeightSemisimple K H M) (hN : WeightSemisimple K H N)

/-- Projection to a weight space as an endomorphism of the entire module. -/
def projection (χ : H →ₗ[K] K) : Module.End K M :=
  (LieModule.weightSpace M χ).toSubmodule.subtype.comp (weightProjection hM χ)

private theorem decompose_weight (χ : H →ₗ[K] K) (x : LieModule.weightSpace M χ) :
    weightDecompositionEquiv hM (x : M) = DFinsupp.single χ x := by
  apply DFinsupp.ext
  intro ψ
  change weightProjection hM ψ x =
    (DFinsupp.single χ x : Π₀ η : H →ₗ[K] K, LieModule.weightSpace M η) ψ
  by_cases h : χ = ψ
  · subst ψ
    rw [weightProjection_same, DFinsupp.single_eq_same]
  · rw [weightProjection_ne hM ψ χ h, DFinsupp.single_eq_of_ne (Ne.symm h)]

/-- An operator shifts weights by `α` if it sends the `χ` space into the `α + χ` space. -/
def Shifts (α : H →ₗ[K] K) (f : M →ₗ[K] N) : Prop :=
  ∀ (χ : H →ₗ[K] K) (x : LieModule.weightSpace M χ),
    f (x : M) ∈ LieModule.weightSpace N (α + χ)

/-- A weight shift moves the corresponding weight projection past the operator. -/
theorem projection_comp_shift (α χ : H →ₗ[K] K) (f : M →ₗ[K] N) (hf : Shifts α f) :
    (projection hN (α + χ)).comp f = f.comp (projection hM χ) := by
  apply linearMap_ext_weight hM
  intro ψ x
  let y : LieModule.weightSpace N (α + ψ) := ⟨f (x : M), hf ψ x⟩
  change (weightProjection hN (α + χ) (y : N) : N) = f (weightProjection hM χ (x : M) : M)
  by_cases h : ψ = χ
  · subst ψ
    rw [weightProjection_same, weightProjection_same]
  · have h' : α + ψ ≠ α + χ := fun e => h (add_left_cancel e)
    rw [weightProjection_ne hN (α + χ) (α + ψ) h' y, weightProjection_ne hM χ ψ h x]
    exact (map_zero f).symm

/-- Keep the component of the image that has the same weight as its input. -/
def part (f : M →ₗ[K] N) : M →ₗ[K] N :=
  (DFinsupp.lsum K (fun χ : H →ₗ[K] K =>
    (projection hN χ).comp (f.comp (LieModule.weightSpace M χ).toSubmodule.subtype))).comp
    (weightDecompositionEquiv hM).toLinearMap

theorem part_apply_weight (f : M →ₗ[K] N) (χ : H →ₗ[K] K) (x : LieModule.weightSpace M χ) :
    part hM hN f (x : M) = projection hN χ (f (x : M)) := by
  change DFinsupp.lsum K _ (weightDecompositionEquiv hM (x : M)) = _
  rw [decompose_weight hM χ x, DFinsupp.lsum_single] <;> rfl

theorem part_preserves_weight (f : M →ₗ[K] N) (χ : H →ₗ[K] K) (x : LieModule.weightSpace M χ) :
    part hM hN f (x : M) ∈ LieModule.weightSpace N χ := by
  rw [part_apply_weight]
  exact (weightProjection hN χ (f (x : M))).property

/-- Every already weight-preserving map equals its selected part. -/
theorem part_eq (f : M →ₗ[K] N) (hf : Shifts (0 : H →ₗ[K] K) f) : part hM hN f = f := by
  apply linearMap_ext_weight hM
  intro χ x
  have hx : f (x : M) ∈ LieModule.weightSpace N χ := by simpa only [zero_add] using hf χ x
  let y : LieModule.weightSpace N χ := ⟨f (x : M), hx⟩
  rw [part_apply_weight]
  change (weightProjection hN χ (y : N) : N) = (y : N)
  rw [weightProjection_same]

/-- Taking the weight-preserving part retains commutation with any common weight shift. -/
theorem part_comp_shift (α : H →ₗ[K] K) (f : M →ₗ[K] N)
    (a : Module.End K M) (b : Module.End K N) (ha : Shifts α a) (hb : Shifts α b)
    (h : f.comp a = b.comp f) : (part hM hN f).comp a = b.comp (part hM hN f) := by
  apply linearMap_ext_weight hM
  intro χ x
  let y : LieModule.weightSpace M (α + χ) := ⟨a (x : M), ha χ x⟩
  change part hM hN f (y : M) = b (part hM hN f (x : M))
  rw [part_apply_weight, part_apply_weight]
  have hx : f (a (x : M)) = b (f (x : M)) := LinearMap.congr_fun h (x : M)
  change projection hN (α + χ) (f (a (x : M))) = b (projection hN χ (f (x : M)))
  rw [hx]
  exact LinearMap.congr_fun (projection_comp_shift hN hN α χ b hb) (f (x : M))

/-- Addition of maps commutes with taking their weight-preserving parts. -/
theorem part_add (f g : M →ₗ[K] N) : part hM hN (f + g) = part hM hN f + part hM hN g := by
  apply linearMap_ext_weight hM
  intro χ x
  simp only [LinearMap.add_apply, part_apply_weight, map_add]

variable {P : Type*} [AddCommGroup P] [Module K P] [LieRingModule H P] [LieModule K H P]
  (hP : WeightSemisimple K H P)

/-- Taking the weight-preserving part commutes with weight-preserving postcomposition. -/
theorem part_postcompose (f : M →ₗ[K] N) (q : N →ₗ[K] P) (hq : Shifts (0 : H →ₗ[K] K) q) :
    part hM hP (q.comp f) = q.comp (part hM hN f) := by
  apply linearMap_ext_weight hM
  intro χ x
  change part hM hP (q.comp f) (x : M) = q (part hM hN f (x : M))
  rw [part_apply_weight, part_apply_weight]
  simpa only [LinearMap.comp_apply, zero_add] using
    LinearMap.congr_fun (projection_comp_shift hN hP (0 : H →ₗ[K] K) χ q hq) (f (x : M))

/-- Taking the weight-preserving part commutes with weight-preserving precomposition. -/
theorem part_precompose (f : N →ₗ[K] P) (q : M →ₗ[K] N) (hq : Shifts (0 : H →ₗ[K] K) q) :
    part hM hP (f.comp q) = (part hN hP f).comp q := by
  apply linearMap_ext_weight hM
  intro χ x
  let y : LieModule.weightSpace N χ := ⟨q (x : M), by simpa only [zero_add] using hq χ x⟩
  change part hM hP (f.comp q) (x : M) = part hN hP f (y : N)
  rw [part_apply_weight, part_apply_weight]
  rfl

end BGG.WeightHomogeneous
