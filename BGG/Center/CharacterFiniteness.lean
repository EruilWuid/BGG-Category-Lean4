import BGG.Center.Blocks
import BGG.Center.SimpleCharacter
import BGG.Center.InvariantSeparation
import Mathlib.Algebra.Module.Submodule.Union

noncomputable section
namespace BGG.Center

/-- Over an infinite field a linear functional which agrees pointwise with
one of finitely many functionals must equal one fixed member of the family. -/
theorem linearMap_mem_of_pointwise_mem {K V ι : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] [Finite ι]
    (f : V →ₗ[K] K) (fs : ι → V →ₗ[K] K)
    (h : ∀ v, ∃ i, f v = fs i v) : ∃ i, f = fs i := by
  by_contra! hn
  have hd (i : ι) : ∃ v, (f - fs i) v ≠ 0 := by
    by_contra! he
    apply hn i
    ext v
    exact sub_eq_zero.mp (he v)
  obtain ⟨v, hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (fun i => f - fs i) hd
  obtain ⟨i, hi⟩ := h v
  exact hv i (sub_eq_zero.mpr hi)

/-- The pointwise product condition determines a member of a finite list of characters. -/
theorem algHom_mem_of_prod_sub_eq_zero {K A : Type*} [Field K] [Infinite K]
    [Ring A] [Algebra K A] (χ : A →ₐ[K] K) (cs : List (A →ₐ[K] K))
    (h : ∀ a, (cs.map fun ψ => χ a - ψ a).prod = 0) : χ ∈ cs := by
  classical
  obtain ⟨i, hi⟩ := linearMap_mem_of_pointwise_mem χ.toLinearMap
    (fun i : {ψ // ψ ∈ cs} => i.val.toLinearMap) (by
      intro a
      obtain ⟨ψ, hψ, he⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp (h a))
      exact ⟨⟨ψ, hψ⟩, sub_eq_zero.mp he⟩)
  have he : χ = i.val := AlgHom.ext (fun a => LinearMap.congr_fun hi a)
  exact he ▸ i.property

open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
variable {M P : Type*} [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup P] [Module K P] [Module (UniversalEnvelopingAlgebra K L) P]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) P]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K P]

theorem map_centralDifference_prod
    (f : M →ₗ[UniversalEnvelopingAlgebra K L] P) (weights : List (H →ₗ[K] K))
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) (m : M) :
    f ((weights.map fun μ => centralDifference H Δ μ z).prod m) =
      (weights.map fun μ => centralDifference H Δ μ z).prod (f m) := by
  induction weights with
  | nil => rfl
  | cons μ ws ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply,
      centralDifference_apply, map_sub, map_smul, ih]
    have hs (a : K) (v : M) : f (a • v) = a • f v := (f.restrictScalars K).map_smul a v
    rw [hs, ih]

/-- A scalar central action evaluates the annihilating product pointwise. -/
theorem centralDifference_prod_of_scalar
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (hχ : ∀ z (m : M), z.val • m = χ z • m)
    (weights : List (H →ₗ[K] K))
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) (m : M) :
    (weights.map fun μ => centralDifference H Δ μ z).prod m =
      (weights.map fun μ => χ z - centralCharacter H Δ μ z).prod • m := by
  induction weights with
  | nil => simp
  | cons μ ws ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply,
      centralDifference_apply, hχ, ih, ← sub_smul, smul_smul, sub_mul]




/-- A central annihilator on M constrains scalar characters on every nonzero subquotient. -/
theorem subquotient_character_mem_of_annihilator
    (weights : List (H →ₗ[K] K))
    (hann : ∀ z : Subalgebra.center K (UniversalEnvelopingAlgebra K L),
      (weights.map fun μ => centralDifference (M := M) H Δ μ z).prod = 0)
    (Q : Submodule (UniversalEnvelopingAlgebra K L) M)
    (J : Submodule (UniversalEnvelopingAlgebra K L) Q)
    [Nontrivial (Q ⧸ J)]
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
    (hχ : ∀ z (v : Q ⧸ J), z.val • v = χ z • v) :
    χ ∈ weights.map (centralCharacter H Δ) := by
  apply algHom_mem_of_prod_sub_eq_zero
  intro z
  obtain ⟨v, hv⟩ := exists_ne (0 : Q ⧸ J)
  obtain ⟨q, hq⟩ := J.mkQ_surjective v
  have hQ : (weights.map fun μ => centralDifference (M := Q) H Δ μ z).prod q = 0 := by
    apply Q.subtype_injective
    rw [map_centralDifference_prod H Δ Q.subtype, hann]
    rfl
  have hV : (weights.map fun μ => centralDifference (M := Q ⧸ J) H Δ μ z).prod v = 0 := by
    rw [← hq, ← map_centralDifference_prod H Δ J.mkQ, hQ, map_zero]
  rw [centralDifference_prod_of_scalar H Δ χ hχ] at hV
  have hzero := (smul_eq_zero.mp hV).resolve_right hv
  simpa only [List.map_map, Function.comp_def] using hzero

/-- A single finite list controls the scalar central characters of all nonzero
subquotients of an actual O object. -/
theorem exists_finite_subquotient_characters
    (hO : IsInCategoryO K L H (nPos H Δ) M) :
    ∃ weights : List (H →ₗ[K] K),
      ∀ (Q : Submodule (UniversalEnvelopingAlgebra K L) M)
        (J : Submodule (UniversalEnvelopingAlgebra K L) Q)
        (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K),
      Nontrivial (Q ⧸ J) →
      (∀ z (v : Q ⧸ J), z.val • v = χ z • v) →
      χ ∈ weights.map (centralCharacter H Δ) := by
  obtain ⟨weights, hann⟩ := exists_centralCharacter_annihilator H Δ hO
  refine ⟨weights, ?_⟩
  intro Q J χ hn hχ
  let := hn
  exact subquotient_character_mem_of_annihilator H Δ weights hann Q J χ hχ

end BGG.Center

