import BGG.CategoryO.WeightExact
import BGG.Weight.Character
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Additivity of formal weight-character coefficients in short exact sequences. -/
namespace BGG
open Module
variable {K H M N P : Type*} [Field K] [LieRing H] [LieAlgebra K H]
  [LieRing.IsNilpotent H]
  [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]
  [AddCommGroup N] [Module K N] [LieRingModule H N] [LieModule K H N]
  [AddCommGroup P] [Module K P] [LieRingModule H P] [LieModule K H P]

/-- Restriction to a weight preserves exactness when the first map is injective. -/
theorem weightSpaceMap_range_eq_ker (f : M →ₗ⁅K,H⁆ N) (g : N →ₗ⁅K,H⁆ P)
    (hf : Function.Injective f) (hex : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap)
    (χ : H →ₗ[K] K) :
    LinearMap.range (weightSpaceMap f χ) = LinearMap.ker (weightSpaceMap g χ) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    apply Subtype.ext
    have hm : f x.val ∈ LinearMap.ker g.toLinearMap := hex ▸ LinearMap.mem_range_self _ x.val
    exact hm
  · intro hy
    have hy₀ : (y : N) ∈ LinearMap.ker g.toLinearMap := congrArg Subtype.val hy
    rw [← hex] at hy₀
    obtain ⟨x, hx⟩ := hy₀
    change f x = (y : N) at hx
    have hxw : x ∈ LieModule.weightSpace M χ := by
      rw [LieModule.mem_weightSpace]
      intro h
      apply hf
      rw [map_smul, f.map_lie, hx]
      exact (LieModule.mem_weightSpace χ y.val).mp y.property h
    exact ⟨⟨x, hxw⟩, Subtype.ext hx⟩

/-- Character coefficients add in a short exact sequence of ordinary weight modules. -/
theorem weightCharacter_add_of_exact (f : M →ₗ⁅K,H⁆ N) (g : N →ₗ⁅K,H⁆ P)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap)
    (hN : WeightSemisimple K H N) (χ : H →ₗ[K] K)
    [Module.Finite K (LieModule.weightSpace N χ)] :
    weightCharacter (M := N) χ = weightCharacter (M := M) χ + weightCharacter (M := P) χ := by
  have hfw : Function.Injective (weightSpaceMap f χ) := by
    intro x y h
    apply Subtype.ext
    exact hf (congrArg Subtype.val h)
  have hgw := weightSpaceMap_surjective hN g hg χ
  have hr := (weightSpaceMap g χ).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hgw, finrank_top,
    ← weightSpaceMap_range_eq_ker f g hf hex χ,
    ← (LinearEquiv.ofInjective (weightSpaceMap f χ) hfw).finrank_eq] at hr
  simpa only [weightCharacter, add_comm] using hr.symm

end BGG

