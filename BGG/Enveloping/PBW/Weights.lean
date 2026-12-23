import BGG.Enveloping.PBW.Blocks
import BGG.Lie.RootBasis
import BGG.Verma.HighestWeight
import BGG.CategoryO.Predicates

/-! Cartan weights of negative PBW words and their highest-weight quotient vectors. -/
noncomputable section
namespace BGG.PBW
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L N I : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing N] [LieAlgebra R N]

private theorem commutator_mul {A : Type*} [Ring A] (h x y : A) :
    ⁅h, x * y⁆ = ⁅h, x⁆ * y + x * ⁅h, y⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
  abel

/-- The weight of a product of homogeneous Lie generators is the sum of their weights. -/
theorem lie_envelopingMap_word (b : Basis I R N) (f : N →ₗ⁅R⁆ L)
    (h : L) (χ : I → R) (he : ∀ i, ⁅h, f (b i)⁆ = χ i • f (b i)) (w : List I) :
    ⁅UniversalEnvelopingAlgebra.ι R h, envelopingMap f (word b w)⁆ =
      (w.map χ).sum • envelopingMap f (word b w) := by
  induction w with
  | nil => simp [Ring.lie_def]
  | cons i w ih =>
    simp only [word_cons, map_mul, envelopingMap_iota, List.map_cons, List.sum_cons]
    rw [commutator_mul, ← LieHom.map_lie, he i, map_smul, ih]
    simp only [smul_mul_assoc, mul_smul_comm, add_smul]

/-- A homogeneous enveloping element shifts a highest-weight generator by its weight. -/
theorem homogeneous_smul_highestWeight (H P : LieSubalgebra R L) (μ : H →ₗ[R] R)
    (u : UniversalEnvelopingAlgebra R L) (χ : H →ₗ[R] R)
    (hu : ∀ h : H, ⁅UniversalEnvelopingAlgebra.ι R (h : L), u⁆ = χ h • u) (h : H) :
    UniversalEnvelopingAlgebra.ι R (h : L) • (u • HighestWeightQuotient.generator H P μ) =
      (μ h + χ h) • (u • HighestWeightQuotient.generator H P μ) := by
  have he : UniversalEnvelopingAlgebra.ι R (h : L) * u =
      χ h • u + u * UniversalEnvelopingAlgebra.ι R (h : L) := by
    have := hu h
    rw [Ring.lie_def, sub_eq_iff_eq_add] at this
    exact this
  rw [← mul_smul, he, add_smul, smul_assoc, mul_smul,
    HighestWeightQuotient.cartan_generator]
  simp only [smul_comm u, add_smul]
  abel

end BGG.PBW

namespace BGG.Lie.RootTriangular
open LieAlgebra LieAlgebra.IsKilling Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The image in U(g) of a word in the actual negative-root homogeneous basis. -/
def negativeWord (w : List (Fin (finrank K (nNeg H Δ)))) : UniversalEnvelopingAlgebra K L :=
  PBW.envelopingMap (nNeg H Δ).incl (PBW.word (negativeRootBasis H Δ) w)

/-- The root weight of a negative PBW word. -/
def negativeWordWeight (w : List (Fin (finrank K (nNeg H Δ)))) : Dual K H :=
  (w.map (negativeRootWeight H Δ)).sum

theorem lie_negativeWord (h : H) (w : List (Fin (finrank K (nNeg H Δ)))) :
    ⁅UniversalEnvelopingAlgebra.ι K (h : L), negativeWord H Δ w⁆ =
      negativeWordWeight H Δ w h • negativeWord H Δ w := by
  have he := PBW.lie_envelopingMap_word (negativeRootBasis H Δ) (nNeg H Δ).incl
    (h : L) (fun i => negativeRootWeight H Δ i h) (lie_negativeRootBasis H Δ h) w
  have hs : (w.map (fun i => negativeRootWeight H Δ i h)).sum =
      (w.map (negativeRootWeight H Δ)).sum h := by
    clear he
    induction w <;> simp_all
  simpa only [negativeWord, negativeWordWeight, hs] using he

theorem negativeWord_smul_generator_weight (μ : H →ₗ[K] K) (h : H)
    (w : List (Fin (finrank K (nNeg H Δ)))) :
    UniversalEnvelopingAlgebra.ι K (h : L) •
        (negativeWord H Δ w • BGG.HighestWeightQuotient.generator H (nPos H Δ) μ) =
      (μ + negativeWordWeight H Δ w) h •
        (negativeWord H Δ w • BGG.HighestWeightQuotient.generator H (nPos H Δ) μ) :=
  PBW.homogeneous_smul_highestWeight H (nPos H Δ) μ (negativeWord H Δ w)
    (negativeWordWeight H Δ w) (fun h => lie_negativeWord H Δ h w) h

end BGG.Lie.RootTriangular

namespace BGG
open Module
variable {K H M I : Type*} [Field K] [LieRing H] [LieAlgebra K H]
  [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]

/-- An eigenvector basis supplies the ordinary weight decomposition. -/
theorem weightSemisimple_of_basis (b : Basis I K M) (χ : I → H →ₗ[K] K)
    (hb : ∀ i h, ⁅h, b i⁆ = χ i h • b i) : WeightSemisimple K H M := by
  unfold WeightSemisimple
  apply LieSubmodule.iSup_toSubmodule_eq_top.mp
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro x ⟨i, rfl⟩
  exact Submodule.mem_iSup_of_mem (χ i) ((LieModule.mem_weightSpace _ _).mpr (hb i))

/-- Coordinates of a homogeneous basis diagonalize every acting Cartan element. -/
theorem basis_repr_lie (b : Basis I K M) (χ : I → H →ₗ[K] K)
    (hb : ∀ i h, ⁅h, b i⁆ = χ i h • b i) (h : H) (x : M) (i : I) :
    b.repr ⁅h, x⁆ i = χ i h * b.repr x i := by
  classical
  have he : (b.coord i).comp (LieModule.toEnd K H M h) = χ i h • b.coord i := by
    apply b.ext
    intro j
    by_cases hij : j = i
    · subst j; simp [hb]
    · simp [hb, Ne.symm hij]
  exact LinearMap.congr_fun he x

/-- An ordinary weight space is exactly the span of basis vectors with that weight. -/
theorem weightSpace_eq_span_basis (b : Basis I K M) (χ : I → H →ₗ[K] K)
    (hb : ∀ i h, ⁅h, b i⁆ = χ i h • b i) (ψ : H →ₗ[K] K) :
    (LieModule.weightSpace M ψ).toSubmodule = Submodule.span K (b '' {i | χ i = ψ}) := by
  classical
  apply le_antisymm
  · intro x hx
    rw [b.mem_span_image]
    intro i hi
    have hn : b.repr x i ≠ 0 := Finsupp.mem_support_iff.mp hi
    apply LinearMap.ext
    intro h
    have he := basis_repr_lie b χ hb h x i
    rw [(LieModule.mem_weightSpace ψ x).mp hx h, map_smul, Finsupp.smul_apply,
      smul_eq_mul] at he
    exact (mul_right_cancel₀ hn he).symm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change χ i = ψ at hi
    change b i ∈ LieModule.weightSpace M ψ
    rw [LieModule.mem_weightSpace]
    intro h
    simpa only [hi] using hb i h

/-- Finite fibers of basis weights imply finite-dimensional ordinary weight spaces. -/
theorem finiteDimensional_weightSpace_of_basis (b : Basis I K M) (χ : I → H →ₗ[K] K)
    (hb : ∀ i h, ⁅h, b i⁆ = χ i h • b i) (ψ : H →ₗ[K] K)
    (hfin : {i | χ i = ψ}.Finite) : Module.Finite K (LieModule.weightSpace M ψ) := by
  have he := weightSpace_eq_span_basis b χ hb ψ
  let := FiniteDimensional.span_of_finite (K := K) (hfin.image b)
  exact Module.Finite.equiv (LinearEquiv.ofEq _ _ he).symm
end BGG




