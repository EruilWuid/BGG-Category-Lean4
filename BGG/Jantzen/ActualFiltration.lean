import BGG.Jantzen.DeformationFormReduction

/-! The actual Jantzen filtration and its first layer, without generic nondegeneracy assumptions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)
local notation "U" => UniversalEnvelopingAlgebra K L

/-- The actual divisibility lattice, stable under the entire enveloping algebra. -/
def formLattice (i : ℕ) : Submodule U (LocalSpace H Δ μ) where
  carrier := {x | ∀ y, localParameter K ^ i ∣ form H Δ μ (localParameter K) x y}
  zero_mem' := by intro y; simp
  add_mem' hx hz := by intro y; simpa only [map_add,LinearMap.add_apply] using dvd_add (hx y) (hz y)
  smul_mem' a x hx := by intro y; rw [form_contravariant]; exact hx _

/-- The actual image of the divisibility lattice in the original reduced Verma module. -/
def reducedFiltration (i : ℕ) : Submodule U (Verma.Space H Δ μ) :=
  (formLattice H Δ μ i).map (localEvaluate H Δ μ)

/-- Divisibility by larger powers gives smaller actual lattices. -/
theorem formLattice_antitone : Antitone (formLattice H Δ μ) := by
  intro i j hij x hx y
  exact dvd_trans (pow_dvd_pow (localParameter K) hij) (hx y)

/-- The actual reduced images form a descending filtration by U(g)-submodules. -/
theorem reducedFiltration_antitone : Antitone (reducedFiltration H Δ μ) := by
  intro i j hij
  exact Submodule.map_mono (formLattice_antitone H Δ μ hij)

/-- The zeroth actual lattice is the entire local module. -/
theorem formLattice_zero : formLattice H Δ μ 0 = ⊤ := by
  ext x
  simp [formLattice]

/-- The zeroth reduced image is the whole original Verma module. -/
theorem reducedFiltration_zero : reducedFiltration H Δ μ 0 = ⊤ := by
  rw [reducedFiltration,formLattice_zero,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (localEvaluate_surjective H Δ μ)

/-- Evaluation vanishes exactly on multiples of the actual local parameter. -/
theorem localEval_eq_zero_iff_dvd (a : LocalRing K) :
    localEval K a = 0 ↔ localParameter K ∣ a := by
  have he := local_parameter_exact K a
  change localEval K a = 0 ↔ ∃ b, localParameter K * b = a at he
  exact he.trans ⟨fun ⟨b,hb⟩ => ⟨b,hb.symm⟩, fun ⟨b,hb⟩ => ⟨b,hb.symm⟩⟩

/-- The first lattice is precisely the inverse image of the original form radical. -/
theorem mem_formLattice_one (x : LocalSpace H Δ μ) :
    x ∈ formLattice H Δ μ 1 ↔
      ∀ z : Verma.Space H Δ μ, Verma.shapovalovBilin H Δ μ (localEvaluate H Δ μ x) z = 0 := by
  constructor
  · intro hx z
    obtain ⟨y,rfl⟩ := localEvaluate_surjective H Δ μ z
    rw [← form_reduction]
    apply (localEval_eq_zero_iff_dvd _).mpr
    simpa only [pow_one] using hx y
  · intro hx y
    rw [pow_one, ← localEval_eq_zero_iff_dvd, form_reduction]
    exact hx _

/-- The first actual reduced Jantzen layer is the unique maximal Verma submodule. -/
theorem reducedFiltration_one : reducedFiltration H Δ μ 1 = Verma.maximalSubmodule H Δ μ := by
  rw [← Verma.shapovalovForm_radical]
  ext z
  rw [reducedFiltration,Submodule.mem_map,IsContravariant.mem_radical]
  change (∃ x, x ∈ formLattice H Δ μ 1 ∧ localEvaluate H Δ μ x = z) ↔
    ∀ y, Verma.shapovalovBilin H Δ μ z y = 0
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (mem_formLattice_one H Δ μ x).mp hx
  · intro hz
    obtain ⟨x,rfl⟩ := localEvaluate_surjective H Δ μ z
    exact ⟨x,(mem_formLattice_one H Δ μ x).mpr hz,rfl⟩

/-- The first quotient of the actual filtration is the existing simple Verma quotient. -/
def firstQuotientEquiv :
    (Verma.Space H Δ μ ⧸ reducedFiltration H Δ μ 1) ≃ₗ[U]
      (Verma.Space H Δ μ ⧸ Verma.maximalSubmodule H Δ μ) :=
  Submodule.quotEquivOfEq _ _ (reducedFiltration_one H Δ μ)

/-- The same actual lattice is also a submodule over the local coefficient DVR. -/
def coefficientLattice (i : ℕ) : Submodule (LocalRing K) (LocalSpace H Δ μ) where
  carrier := {x | ∀ y, localParameter K ^ i ∣ form H Δ μ (localParameter K) x y}
  zero_mem' := by intro y; simp
  add_mem' hx hz := by intro y; simpa only [map_add,LinearMap.add_apply] using dvd_add (hx y) (hz y)
  smul_mem' r x hx := by
    intro y
    simpa only [map_smul,LinearMap.smul_apply,smul_eq_mul] using dvd_mul_of_dvd_right (hx y) r

/-- Enveloping stability and coefficient stability describe exactly the same underlying lattice. -/
theorem mem_coefficientLattice (i : ℕ) (x : LocalSpace H Δ μ) :
    x ∈ coefficientLattice H Δ μ i ↔ x ∈ formLattice H Δ μ i := Iff.rfl

end BGG.Jantzen.Deformation
