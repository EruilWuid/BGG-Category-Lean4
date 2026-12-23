import BGG.Center.FilteredProjection
import BGG.Center.SymmetricRestriction
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L I : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- On the upper Borel the full-root projection is its usual Cartan quotient. -/
theorem rootCartanProjection_borel (bH : Basis I K H) (y : bPos H Δ) :
    rootCartanProjection H bH (y : L) = borelCartan H Δ y := by
  obtain ⟨⟨h,p⟩,rfl⟩ := (BGG.Lie.Triangular.borelEquiv (generatorBasis H Δ)).surjective y
  change rootCartanProjection H bH ((h : L) + (p : L)) =
    BGG.Lie.Triangular.cartanProjection (generatorBasis H Δ)
      (BGG.Lie.Triangular.borelEquiv (generatorBasis H Δ) (h,p))
  rw [map_add, rootCartanProjection_cartan, rootCartanProjection_nPos H bH Δ,
    add_zero, BGG.Lie.Triangular.cartanProjection_borelEquiv]

/-- The triangular PBW Cartan component equals the intrinsic projection along all roots. -/
theorem triangularCartanProjection_eq_rootCartanProjection (bH : Basis I K H) :
    triangularCartanProjection H Δ = rootCartanProjection H bH := by
  ext x
  obtain ⟨⟨xn,xb⟩,rfl⟩ := (negativeBorelEquiv H Δ).surjective x
  have hp : triangularCartanProjection H Δ ((negativeBorelEquiv H Δ) (xn,xb)) =
      borelCartan H Δ xb := by
    change borelCartan H Δ (((negativeBorelEquiv H Δ).symm ((negativeBorelEquiv H Δ) (xn,xb))).2) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [hp, negativeBorelEquiv_apply, map_add, rootCartanProjection_nNeg H bH Δ,
    zero_add, rootCartanProjection_borel]

/-- In the full root basis, the top-symbol substitution is exactly root-variable deletion. -/
theorem projectedPolynomial_fullRoot_reindex {n : ℕ}
    (e : Fin n ≃ (Δ.support ⊕ H.root)) :
    projectedPolynomial H Δ ((fullRootBasis H (cartanBasis H Δ)).reindex e.symm) =
      cartanRestriction.comp (MvPolynomial.renameEquiv K e).toAlgHom := by
  ext i
  simp only [projectedPolynomial, MvPolynomial.aeval_X, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X]
  rw [triangularCartanProjection_eq_rootCartanProjection H Δ (cartanBasis H Δ)]
  simp only [Basis.reindex_apply, Equiv.symm_symm]
  rcases he : e i with j | α
  · rw [fullRootBasis_cartan, rootCartanProjection_cartan]
    simp only [cartanPolynomialGenerator, Basis.constr_basis, cartanRestriction, MvPolynomial.aeval_X, Sum.elim_inl]
  · rw [fullRootBasis_root, rootCartanProjection_root, map_zero]
    simp [cartanRestriction]

/-- Highest HC symbols in actual full-root PBW coordinates are obtained by
setting all root variables to zero. -/
theorem harishChandraProjection_root_polynomial_top {n : ℕ}
    (e : Fin n ≃ (Δ.support ⊕ H.root)) (d : ℕ)
    {u : UniversalEnvelopingAlgebra K L}
    (hu : u ∈ wordFiltration ((fullRootBasis H (cartanBasis H Δ)).reindex e.symm) (d+1)) :
    (cartanPolynomial H Δ (harishChandraProjection H Δ u) -
      cartanRestriction ((MvPolynomial.renameEquiv K e)
        (polynomialCoordinates ((fullRootBasis H (cartanBasis H Δ)).reindex e.symm) u))).totalDegree ≤ d := by
  have ht := harishChandraProjection_polynomial_top H Δ
    ((fullRootBasis H (cartanBasis H Δ)).reindex e.symm) d hu
  rw [projectedPolynomial_fullRoot_reindex] at ht
  exact ht

/-- If HC vanishes, the restriction of the PBW polynomial has strictly smaller degree. -/
theorem cartanRestriction_pbw_totalDegree_le_of_harishChandra_eq_zero {n : ℕ}
    (e : Fin n ≃ (Δ.support ⊕ H.root)) (d : ℕ)
    {u : UniversalEnvelopingAlgebra K L}
    (hu : u ∈ wordFiltration ((fullRootBasis H (cartanBasis H Δ)).reindex e.symm) (d+1))
    (hz : harishChandraProjection H Δ u = 0) :
    (cartanRestriction ((MvPolynomial.renameEquiv K e)
      (polynomialCoordinates ((fullRootBasis H (cartanBasis H Δ)).reindex e.symm) u))).totalDegree ≤ d := by
  have ht := harishChandraProjection_root_polynomial_top H Δ e d hu
  simpa only [hz, map_zero, zero_sub, MvPolynomial.totalDegree_neg] using ht




/-- Root-variable deletion is the standard complement-killing homomorphism. -/
theorem cartanRestriction_eq_killCompl {C N : Type*} :
    cartanRestriction (K := K) (C := C) (N := N) =
      MvPolynomial.killCompl (Sum.inl_injective : Function.Injective (Sum.inl : C → C ⊕ N)) := by
  classical
  ext i : 1
  cases i with
  | inl i =>
    have he := MvPolynomial.killCompl_rename_app
      (Sum.inl_injective : Function.Injective (Sum.inl : C → C ⊕ N))
      (MvPolynomial.X i : MvPolynomial C K)
    simpa only [cartanRestriction, MvPolynomial.aeval_X, Sum.elim_inl, MvPolynomial.rename_X] using he.symm
  | inr i => simp [cartanRestriction, MvPolynomial.killCompl]

/-- Cartan restriction commutes with taking each homogeneous component. -/
theorem cartanRestriction_homogeneousComponent {C N : Type*} (d : ℕ)
    (p : MvPolynomial (C ⊕ N) K) :
    cartanRestriction (MvPolynomial.homogeneousComponent d p) =
      MvPolynomial.homogeneousComponent d (cartanRestriction p) := by
  rw [cartanRestriction_eq_killCompl]
  apply MvPolynomial.ext
  intro a
  simp only [MvPolynomial.coeff_killCompl, MvPolynomial.coeff_homogeneousComponent,
    Finsupp.degree_mapDomain]

/-- A zero HC projection forces zero Cartan restriction of the highest PBW symbol. -/
theorem cartanRestriction_pbw_symbol_eq_zero_of_harishChandra_eq_zero {n : ℕ}
    (e : Fin n ≃ (Δ.support ⊕ H.root)) (d : ℕ)
    {u : UniversalEnvelopingAlgebra K L}
    (hu : u ∈ wordFiltration ((fullRootBasis H (cartanBasis H Δ)).reindex e.symm) (d+1))
    (hz : harishChandraProjection H Δ u = 0) :
    cartanRestriction ((MvPolynomial.renameEquiv K e)
      (MvPolynomial.homogeneousComponent (d+1)
        (polynomialCoordinates ((fullRootBasis H (cartanBasis H Δ)).reindex e.symm) u))) = 0 := by
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_homogeneousComponent,
    cartanRestriction_homogeneousComponent]
  apply MvPolynomial.homogeneousComponent_eq_zero
  exact Nat.lt_succ_of_le (cartanRestriction_pbw_totalDegree_le_of_harishChandra_eq_zero H Δ e d hu hz)



/-- The degree-zero boundary needed for filtration descent. -/
theorem eq_zero_of_harishChandra_eq_zero_of_mem_wordFiltration_zero
    (b : Basis I K L) {u : UniversalEnvelopingAlgebra K L}
    (hu : u ∈ wordFiltration b 0) (hz : harishChandraProjection H Δ u = 0) : u = 0 := by
  have he : envelopingMap H.incl (harishChandraProjection H Δ u) = u := by
    clear hz
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨w, hw, rfl⟩ := hu
      have hw0 : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      simp only [hw0, word_nil, harishChandraProjection_one, map_one]
    | zero => simp only [map_zero]
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul r x _ hx => simp only [map_smul, hx]
  rw [hz, map_zero] at he
  exact he.symm

end BGG.Center

