import BGG.Lie.CEPBWBoundarySymbol

/-! Exhaustion and the kernel of a homogeneous PBW symbol on a coefficient level. -/
noncomputable section
namespace BGG.CEPBWSymbol
open Module PBW
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {n : ℕ}
local notation "U" => UniversalEnvelopingAlgebra K L

theorem level_mono (b : Basis (Fin n) K L) (q : ℕ) :
    Monotone (CEPBWFiltration.level b q) := by
  intro a d had
  apply Submodule.span_mono
  rintro _ ⟨u, hu, w, rfl⟩
  exact ⟨u, wordFiltration_mono b had hu, w, rfl⟩

theorem level_exhaustive (b : Basis (Fin n) K L) (q : ℕ) (z : U ⊗[K] (⋀[K]^q L)) :
    ∃ d, z ∈ CEPBWFiltration.level b q d := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | tmul u w =>
    obtain ⟨d, hd⟩ := exists_mem_wordFiltration b u
    exact ⟨d, CEPBWFiltration.tmul_mem b q d hd w⟩
  | add u v hu hv =>
    obtain ⟨a, ha⟩ := hu
    obtain ⟨d, hd⟩ := hv
    exact ⟨max a d, Submodule.add_mem _ (level_mono b q (le_max_left _ _) ha)
      (level_mono b q (le_max_right _ _) hd)⟩

/-- Remove the degree d polynomial part and return to enveloping coordinates. -/
def remainder (b : Basis (Fin n) K L) (d : ℕ) : U →ₗ[K] U :=
  LinearMap.id - (polynomialCoordinates b).symm.toLinearMap.comp
    ((MvPolynomial.homogeneousComponent d).comp (polynomialCoordinates b).toLinearMap)

theorem remainder_coeff (b : Basis (Fin n) K L) (d : ℕ)
    {u : U} (hu : u ∈ wordFiltration b d) {a : Fin n →₀ ℕ} (ha : d ≤ a.degree) :
    (polynomialCoordinates b (remainder b d u)).coeff a = 0 := by
  simp only [remainder, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, map_sub, LinearEquiv.apply_symm_apply, MvPolynomial.coeff_sub,
    MvPolynomial.coeff_homogeneousComponent]
  split_ifs with hd
  · exact sub_self _
  · rw [sub_zero]
    by_contra h
    have hm := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
    have ht := (mem_wordFiltration_iff_totalDegree b d u).mp hu
    exact hd (le_antisymm (hm.trans ht) ha)

theorem remainder_lower (b : Basis (Fin n) K L) (d : ℕ) {u : U}
    (hu : u ∈ wordFiltration b (d+1)) : remainder b (d+1) u ∈ wordFiltration b d := by
  apply (mem_wordFiltration_iff_totalDegree b d _).mpr
  apply Finset.sup_le
  intro a ha
  change a.degree ≤ d
  by_contra hn
  exact (MvPolynomial.mem_support_iff.mp ha) (remainder_coeff b (d+1) hu (by omega))

theorem remainder_zero (b : Basis (Fin n) K L) {u : U} (hu : u ∈ wordFiltration b 0) :
    remainder b 0 u = 0 := by
  apply (polynomialCoordinates b).injective
  rw [map_zero]
  apply MvPolynomial.ext
  intro a
  simp [remainder_coeff b 0 hu (Nat.zero_le _)]

/-- On chains, subtracting the lifted symbol equals applying the coefficient remainder. -/
theorem tensor_remainder (b : Basis (Fin n) K L) (d q : ℕ) :
    TensorProduct.map (remainder b d) (LinearMap.id (M := (⋀[K]^q L))) =
      LinearMap.id -
        (TensorProduct.map (polynomialCoordinates b).symm.toLinearMap LinearMap.id).comp
          (symbolTensor b d q) := by
  apply TensorProduct.ext'
  intro u w
  simp only [TensorProduct.map_tmul, remainder, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.sub_tmul, symbolTensor]

/-- A zero leading symbol lowers a bounded chain by one coefficient level. -/
theorem level_lower_of_symbol_zero (b : Basis (Fin n) K L) (d q : ℕ)
    {z : U ⊗[K] (⋀[K]^q L)} (hz : z ∈ CEPBWFiltration.level b q (d+1))
    (hs : symbolTensor b (d+1) q z = 0) : z ∈ CEPBWFiltration.level b q d := by
  let r := TensorProduct.map (remainder b (d+1)) (LinearMap.id (M := (⋀[K]^q L)))
  have hlevel : CEPBWFiltration.level b q (d+1) ≤ (CEPBWFiltration.level b q d).comap r := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, w, rfl⟩
    change _ ∈ CEPBWFiltration.level b q d
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    exact CEPBWFiltration.tmul_mem b q d (remainder_lower b d hu) w
  have he : r z = z := by
    rw [show r = _ from tensor_remainder b (d+1) q]
    simp [hs]
  exact he ▸ (hlevel hz)

/-- The symbol in bottom degree is injective on its coefficient level. -/
theorem eq_zero_of_mem_level_zero_of_symbol_zero (b : Basis (Fin n) K L) (q : ℕ)
    {z : U ⊗[K] (⋀[K]^q L)} (hz : z ∈ CEPBWFiltration.level b q 0)
    (hs : symbolTensor b 0 q z = 0) : z = 0 := by
  let r := TensorProduct.map (remainder b 0) (LinearMap.id (M := (⋀[K]^q L)))
  have hlevel : CEPBWFiltration.level b q 0 ≤ r.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, w, rfl⟩
    change r (u ⊗ₜ[K] w) = 0
    rw [TensorProduct.map_tmul, remainder_zero b hu, TensorProduct.zero_tmul]
  have he : r z = z := by
    rw [show r = _ from tensor_remainder b 0 q]
    simp [hs]
  exact he ▸ (hlevel hz)

end BGG.CEPBWSymbol
