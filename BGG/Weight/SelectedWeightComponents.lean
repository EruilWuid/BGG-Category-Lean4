import BGG.Weight.HomogeneousMaps

/-! Selecting shifted components when only the source is an ordinary direct sum of weights. -/

noncomputable section

namespace BGG.WeightHomogeneous

variable {K H X D E : Type*} [Field K] [LieRing H] [LieAlgebra K H] [LieRing.IsNilpotent H]
  [AddCommGroup X] [Module K X] [LieRingModule H X] [LieModule K H X]
  [AddCommGroup D] [Module K D] [AddCommGroup E] [Module K E]
  (hX : WeightSemisimple K H X) (π : (H →ₗ[K] K) → D →ₗ[K] E)

local instance : DecidableEq (H →ₗ[K] K) := Classical.decEq _

/-- On each source weight select the translated target component before summing. -/
def select (α : H →ₗ[K] K) (f : X →ₗ[K] D) : X →ₗ[K] E :=
  (DFinsupp.lsum K (fun χ : H →ₗ[K] K =>
    (π (α+χ)).comp (f.comp (LieModule.weightSpace X χ).toSubmodule.subtype))).comp
    (weightDecompositionEquiv hX).toLinearMap

/-- The formula for a homogeneous input is the chosen target projection. -/
theorem select_apply_weight (α : H →ₗ[K] K) (f : X →ₗ[K] D)
    (χ : H →ₗ[K] K) (v : LieModule.weightSpace X χ) :
    select hX π α f v.val = π (α+χ) (f v.val) := by
  have he : weightDecompositionEquiv hX v.val = DFinsupp.single χ v := by
    apply DFinsupp.ext
    intro ψ
    change weightProjection hX ψ v =
      (DFinsupp.single χ v : Π₀ η : H →ₗ[K] K, LieModule.weightSpace X η) ψ
    by_cases h : χ=ψ
    · subst ψ
      rw [weightProjection_same,DFinsupp.single_eq_same]
    · rw [weightProjection_ne hX ψ χ h,DFinsupp.single_eq_of_ne (Ne.symm h)]
  change DFinsupp.lsum K _ (weightDecompositionEquiv hX v.val) = _
  rw [he,DFinsupp.lsum_single]
  rfl

/-- Selection respects intertwining with a common homogeneous operator. -/
theorem select_intertwines (α β : H →ₗ[K] K) (f : X →ₗ[K] D)
    (a : Module.End K X) (b : Module.End K D) (c : Module.End K E)
    (ha : Shifts β a) (hf : f.comp a = b.comp f)
    (hπ : ∀ χ, (π (β+χ)).comp b = c.comp (π χ)) :
    (select hX π α f).comp a = c.comp (select hX π α f) := by
  apply linearMap_ext_weight hX
  intro χ v
  let w : LieModule.weightSpace X (β+χ) := ⟨a v.val,ha χ v⟩
  change select hX π α f w.val = c (select hX π α f v.val)
  rw [select_apply_weight,select_apply_weight]
  have h := LinearMap.congr_fun hf v.val
  change f (a v.val) = b (f v.val) at h
  change π (α+(β+χ)) (f (a v.val)) = _
  rw [h,show α+(β+χ) = β+(α+χ) from by abel]
  exact LinearMap.congr_fun (hπ (α+χ)) (f v.val)

variable {Y : Type*} [AddCommGroup Y] [Module K Y] [LieRingModule H Y] [LieModule K H Y]
  (hY : WeightSemisimple K H Y)

/-- Precomposition with a weight-preserving map commutes with selection. -/
theorem select_precompose (α : H →ₗ[K] K) (f : Y →ₗ[K] D) (g : X →ₗ[K] Y)
    (hg : Shifts (0 : H →ₗ[K] K) g) :
    select hX π α (f.comp g) = (select hY π α f).comp g := by
  apply linearMap_ext_weight hX
  intro χ v
  let w : LieModule.weightSpace Y χ := ⟨g v.val,by simpa only [zero_add] using hg χ v⟩
  change select hX π α (f.comp g) v.val = select hY π α f w.val
  rw [select_apply_weight,select_apply_weight]
  rfl

end BGG.WeightHomogeneous