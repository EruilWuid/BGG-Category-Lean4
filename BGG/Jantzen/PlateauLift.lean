import BGG.Jantzen.WeightFiltration
import BGG.Jantzen.GlobalRadical

/-! Actual lattice lifts at a repeated reduced Jantzen term.
These are lifting lemmas, not a no-gap theorem: maximal support and the central
character obstruction are supplied in subsequent modules. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance] Verma.lieRingModule Verma.lieModule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)
local notation "R" => LocalRing K
local notation "π" => localParameter K
local notation "M" => LocalSpace H Δ μ
local notation "U" => UniversalEnvelopingAlgebra K L

/-- Dividing an actual lattice vector by one parameter lowers its lattice index by one. -/
theorem parameter_smul_mem_formLattice_iff (n : ℕ) (x : M) :
    π • x ∈ formLattice H Δ μ (n+1) ↔ x ∈ formLattice H Δ μ n := by
  change (∀ y, π^(n+1) ∣ form H Δ μ π (π • x) y) ↔
    ∀ y, π^n ∣ form H Δ μ π x y
  simp only [LinearMap.map_smul₂, smul_eq_mul, pow_succ']
  exact forall_congr' fun y =>
    mul_dvd_mul_iff_left (localParameter_irreducible K).ne_zero

/-- Parameter division preserves the actual deformed weight. -/
theorem parameter_smul_mem_weightSpace_iff (ν : H →ₗ[K] K) (x : M) :
    π • x ∈ weightSpace H Δ μ π ν ↔ x ∈ weightSpace H Δ μ π ν := by
  constructor
  · intro hx h
    apply (smul_right_injective _ (localParameter_irreducible K).ne_zero)
    have he := hx h
    rw [map_smul, smul_comm] at he
    exact he
  · exact fun hx => (weightSpace H Δ μ π ν).smul_mem π hx

/-- A root operator shifts a deformed weight by its actual root. -/
theorem iota_smul_mem_weightSpace {ν α : H →ₗ[K] K} (e : L)
    (he : ∀ h : H, ⁅(h : L), e⁆ = α h • e)
    {x : M} (hx : x ∈ weightSpace H Δ μ π ν) :
    UniversalEnvelopingAlgebra.ι K e • x ∈ weightSpace H Δ μ π (ν+α) := by
  intro h
  have hcomm : UniversalEnvelopingAlgebra.ι K (h : L) * UniversalEnvelopingAlgebra.ι K e =
      α h • UniversalEnvelopingAlgebra.ι K e +
        UniversalEnvelopingAlgebra.ι K e * UniversalEnvelopingAlgebra.ι K (h : L) := by
    have hh := (UniversalEnvelopingAlgebra.ι K).map_lie (h : L) e
    rw [he h, map_smul, Ring.lie_def] at hh
    exact (sub_eq_iff_eq_add.mp hh.symm)
  change UniversalEnvelopingAlgebra.ι K (h : L) •
    (UniversalEnvelopingAlgebra.ι K e • x) = _
  have hxh := hx h
  change UniversalEnvelopingAlgebra.ι K (h : L) • x = _ at hxh
  rw [← mul_smul, hcomm, add_smul, smul_assoc, mul_smul, hxh,
    smul_comm (UniversalEnvelopingAlgebra.ι K e)]
  simp only [LinearMap.add_apply, map_add, add_smul, algebraMap_smul]
  abel

/-- Weight vectors in a reduced actual term have lifts in the same exact deformed weight. -/
theorem exists_weight_lift (n : ℕ) (ν : H →ₗ[K] K)
    (v : LieModule.weightSpace (Verma.Space H Δ μ) (μ+ν))
    (hv : (v : Verma.Space H Δ μ) ∈ reducedFiltration H Δ μ n) :
    ∃ x : M, x ∈ formLattice H Δ μ n ∧ x ∈ weightSpace H Δ μ π ν ∧
      localEvaluate H Δ μ x = v := by
  obtain ⟨y,hy,hyv⟩ := Submodule.mem_map.mp hv
  refine ⟨weightProjection H Δ μ π ν y, ?_, (weightProjection H Δ μ π ν y).property, ?_⟩
  · exact (weight_mem_lattice_iff H Δ μ ν _ n).mp
      (weightProjection_mem_lattice H Δ μ ν n hy)
  · rw [← weightEvaluate_coe, weightEvaluate_projection, hyv, originalWeightProjection_self]

/-- If the reduced next lattice has no vectors of a weight, a vector of that weight
in its next integral lattice is divisible by the parameter twice. -/
theorem exists_parameter_sq_of_weight_vanishing (n : ℕ) (ν : H →ₗ[K] K)
    (hzero : ∀ v : LieModule.weightSpace (Verma.Space H Δ μ) (μ+ν),
      (v : Verma.Space H Δ μ) ∈ reducedFiltration H Δ μ n → v = 0)
    {x : M} (hx : x ∈ formLattice H Δ μ (n+1))
    (hw : x ∈ weightSpace H Δ μ π ν) : ∃ y : M, π^2 • y = x := by
  have hz : localEvaluate H Δ μ x = 0 := by
    have hv := hzero (weightEvaluate H Δ μ ν ⟨x,hw⟩)
      (Submodule.mem_map.mpr ⟨x, formLattice_antitone H Δ μ (Nat.le_succ n) hx, (weightEvaluate_coe H Δ μ ν ⟨x,hw⟩).symm⟩)
    simpa only [weightEvaluate_coe, Submodule.coe_zero] using congrArg Subtype.val hv
  obtain ⟨y,hy⟩ := (localEvaluate_eq_zero_iff H Δ μ x).mp hz
  have hyn : y ∈ formLattice H Δ μ n :=
    (parameter_smul_mem_formLattice_iff H Δ μ n y).mp (hy ▸ hx)
  have hyw : y ∈ weightSpace H Δ μ π ν :=
    (parameter_smul_mem_weightSpace_iff H Δ μ ν y).mp (hy ▸ hw)
  have hyz : localEvaluate H Δ μ y = 0 := by
    have hv := hzero (weightEvaluate H Δ μ ν ⟨y,hyw⟩)
      (Submodule.mem_map.mpr ⟨y,hyn,(weightEvaluate_coe H Δ μ ν ⟨y,hyw⟩).symm⟩)
    simpa only [weightEvaluate_coe, Submodule.coe_zero] using congrArg Subtype.val hv
  obtain ⟨z,hz⟩ := (localEvaluate_eq_zero_iff H Δ μ y).mp hyz
  exact ⟨z, by rw [pow_two, mul_smul, hz, hy]⟩

/-- At a repeated reduced term, a vector whose higher root weights vanish admits
an actual lattice lift annihilated by those root operators modulo the parameter square. -/
theorem exists_plateau_lift (n : ℕ) (ν : H →ₗ[K] K)
    (hplateau : reducedFiltration H Δ μ n = reducedFiltration H Δ μ (n+1))
    (v : LieModule.weightSpace (Verma.Space H Δ μ) (μ+ν))
    (hv : (v : Verma.Space H Δ μ) ∈ reducedFiltration H Δ μ n)
    (I : Type*) (α : I → H →ₗ[K] K) (e : I → L)
    (he : ∀ i (h : H), ⁅(h : L), e i⁆ = α i h • e i)
    (hzero : ∀ i, ∀ w : LieModule.weightSpace (Verma.Space H Δ μ) (μ+(ν+α i)),
      (w : Verma.Space H Δ μ) ∈ reducedFiltration H Δ μ n → w = 0) :
    ∃ x : M, x ∈ formLattice H Δ μ (n+1) ∧ x ∈ weightSpace H Δ μ π ν ∧
      localEvaluate H Δ μ x = v ∧
      ∀ i, ∃ y : M, π^2 • y = UniversalEnvelopingAlgebra.ι K (e i) • x := by
  obtain ⟨x,hxn,hxw,hxv⟩ := exists_weight_lift H Δ μ (n+1) ν v (hplateau ▸ hv)
  refine ⟨x,hxn,hxw,hxv,?_⟩
  intro i
  exact exists_parameter_sq_of_weight_vanishing H Δ μ n (ν+α i) (hzero i)
    ((formLattice H Δ μ (n+1)).smul_mem _ hxn)
    (iota_smul_mem_weightSpace H Δ μ (e i) (he i) hxw)

end BGG.Jantzen.Deformation


