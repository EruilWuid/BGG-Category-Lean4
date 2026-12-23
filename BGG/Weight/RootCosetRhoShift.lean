import BGG.Weight.RootCosetStabilizer

/-! The genuine root-coset stabilizer is unchanged by the rho shift used in the dot action. -/
noncomputable section
namespace BGG.Weight
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Every genuine Weyl transformation changes rho by an element of the original integral root lattice. -/
theorem weyl_rho_sub_mem_rootLattice (g : (rootSystem H).Aut)
    (hg : g ∈ (rootSystem H).weylGroup) :
    g.weightEquiv (Center.rho H Δ) - Center.rho H Δ ∈ rootLattice H := by
  have hs : Center.simpleReflectionGroup H Δ ≤ rootCosetStabilizer H (Center.rho H Δ) := by
    apply (Subgroup.closure_le (K := rootCosetStabilizer H (Center.rho H Δ))).mpr
    rintro _ ⟨i,rfl⟩
    apply integralReflection_mem_rootCosetStabilizer H (Center.rho H Δ) i
    refine ⟨1,?_⟩
    have hc : (rootSystem H).coroot i = (generatorBasis H Δ).h' i :=
      (Subtype.ext (generatorBasis_h H Δ i)).symm
    simp only [hc,Center.rho_coroot,Int.cast_one]
  have hg' : g ∈ Center.simpleReflectionGroup H Δ := by
    rw [Center.simpleReflectionGroup_eq_weylGroup]
    exact hg
  exact (hs hg').2

/-- The unshifted root-lattice coset stabilizer from the book is exactly the shifted one. -/
theorem rootCosetStabilizer_add_rho (lam : H →ₗ[K] K) :
    rootCosetStabilizer H (lam + Center.rho H Δ) = rootCosetStabilizer H lam := by
  ext g
  rw [mem_rootCosetStabilizer_iff,mem_rootCosetStabilizer_iff]
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    have hρ := weyl_rho_sub_mem_rootLattice H Δ g h.1
    have he : (g.weightEquiv (lam + Center.rho H Δ) - (lam + Center.rho H Δ)) -
        (g.weightEquiv (Center.rho H Δ) - Center.rho H Δ) = g.weightEquiv lam - lam := by
      rw [map_add]
      abel
    exact he ▸ (rootLattice H).sub_mem h.2 hρ
  · intro h
    refine ⟨h.1,?_⟩
    have hρ := weyl_rho_sub_mem_rootLattice H Δ g h.1
    have he : (g.weightEquiv lam - lam) +
        (g.weightEquiv (Center.rho H Δ) - Center.rho H Δ) =
        g.weightEquiv (lam + Center.rho H Δ) - (lam + Center.rho H Δ) := by
      rw [map_add]
      abel
    exact he ▸ (rootLattice H).add_mem h.2 hρ

end BGG.Weight
