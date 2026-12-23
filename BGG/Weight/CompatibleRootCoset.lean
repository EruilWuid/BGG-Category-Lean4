import BGG.Weight.RootCosetRhoShift
import BGG.Center.DominantOrbit

/-! Compatible weights have the same actual root-coset stabilizer. -/

noncomputable section

namespace BGG.Weight

open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Every Weyl displacement of an integral weight belongs to the original root lattice. -/
theorem weyl_displacement_mem_rootLattice (δ : H →ₗ[K] K) (hδ : Center.IntegralWeight H Δ δ)
    (g : (rootSystem H).weylGroup) : g • δ - δ ∈ rootLattice H := by
  have h : Center.simpleReflectionGroup H Δ ≤ rootCosetStabilizer H δ := by
    apply (Subgroup.closure_le (K := rootCosetStabilizer H δ)).mpr
    rintro _ ⟨i,rfl⟩
    apply integralReflection_mem_rootCosetStabilizer H δ i
    have he : (rootSystem H).coroot i = (generatorBasis H Δ).h' i :=
      (Subtype.ext (generatorBasis_h H Δ i)).symm
    rw [IntegralRoot,he]
    exact hδ i
  have hg : g.val ∈ Center.simpleReflectionGroup H Δ := by
    rw [Center.simpleReflectionGroup_eq_weylGroup]
    exact g.property
  exact (h hg).2

/-- Adding an integral weight preserves both directions of root-coset stabilization. -/
theorem rootCosetStabilizer_eq_of_compatible (lam mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam)) :
    rootCosetStabilizer H lam = rootCosetStabilizer H mu := by
  ext g
  rw [mem_rootCosetStabilizer_iff,mem_rootCosetStabilizer_iff]
  have he : g.weightEquiv (mu-lam) - (mu-lam) =
      (g.weightEquiv mu - mu) - (g.weightEquiv lam - lam) := by
    rw [map_sub]
    abel
  constructor
  · rintro ⟨hw,hl⟩
    have hm := weyl_displacement_mem_rootLattice H Δ (mu-lam) h ⟨g,hw⟩
    change g.weightEquiv (mu-lam) - (mu-lam) ∈ rootLattice H at hm
    rw [he] at hm
    exact ⟨hw, sub_add_cancel (g.weightEquiv mu - mu) (g.weightEquiv lam - lam) ▸
      (rootLattice H).add_mem hm hl⟩
  · rintro ⟨hw,hm⟩
    have hd := weyl_displacement_mem_rootLattice H Δ (mu-lam) h ⟨g,hw⟩
    change g.weightEquiv (mu-lam) - (mu-lam) ∈ rootLattice H at hd
    rw [he] at hd
    exact ⟨hw, sub_sub_cancel (g.weightEquiv mu - mu) (g.weightEquiv lam - lam) ▸
      (rootLattice H).sub_mem hm hd⟩

end BGG.Weight