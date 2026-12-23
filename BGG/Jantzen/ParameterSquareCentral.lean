import BGG.Jantzen.CentralCharacterMod
import BGG.Jantzen.PlateauLift

/-! Applying the proved modular HC identity to actual parameter-square multiples. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)
local notation "R" => LocalRing K
local notation "π" => localParameter K
local notation "M" => LocalSpace H Δ μ
local notation "U" => UniversalEnvelopingAlgebra K L

/-- The actual coefficient submodule of parameter-power multiples. -/
def parameterPowerSubmodule (n : ℕ) : Submodule R M :=
  LinearMap.range (π^n • (LinearMap.id : M →ₗ[R] M))

@[simp] theorem mem_parameterPowerSubmodule (n : ℕ) (x : M) :
    x ∈ parameterPowerSubmodule H Δ μ n ↔ ∃ y : M, π^n • y = x := Iff.rfl

/-- Every enveloping operator preserves parameter-power multiples. -/
theorem smul_mem_parameterPowerSubmodule (n : ℕ) (u : U) {x : M}
    (hx : x ∈ parameterPowerSubmodule H Δ μ n) :
    u • x ∈ parameterPowerSubmodule H Δ μ n := by
  obtain ⟨y,rfl⟩ := (mem_parameterPowerSubmodule H Δ μ n x).mp hx
  apply (mem_parameterPowerSubmodule H Δ μ n _).mpr
  exact ⟨u • y, (smul_comm u (π^n) y).symm⟩

/-- Killing the actual positive simple generators modulo a stable submodule kills
all of the actual positive Lie subalgebra modulo that submodule. -/
theorem positive_relation_mod_of_generators (S : Submodule R M)
    (hS : ∀ u : U, ∀ x ∈ S, u • x ∈ S) (x : M)
    (hx : ∀ i, UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e i) • x ∈ S)
    (y : nPos H Δ) : UniversalEnvelopingAlgebra.ι K (y : L) • x ∈ S := by
  let T : LieSubalgebra K L :=
    { carrier := {a | UniversalEnvelopingAlgebra.ι K a • x ∈ S}
      zero_mem' := by
        change UniversalEnvelopingAlgebra.ι K (0 : L) • x ∈ S
        simp only [map_zero, zero_smul]; exact S.zero_mem
      add_mem' := by
        intro a b ha hb
        change UniversalEnvelopingAlgebra.ι K (a+b) • x ∈ S
        simpa only [map_add, add_smul] using S.add_mem ha hb
      smul_mem' := by
        intro c a ha
        change UniversalEnvelopingAlgebra.ι K (c • a) • x ∈ S
        simpa only [map_smul, smul_assoc, algebraMap_smul] using S.smul_mem (algebraMap K R c) ha
      lie_mem' := by
        intro a b ha hb
        have hh := S.sub_mem (hS (UniversalEnvelopingAlgebra.ι K a) _ hb)
          (hS (UniversalEnvelopingAlgebra.ι K b) _ ha)
        change UniversalEnvelopingAlgebra.ι K ⁅a,b⁆ • x ∈ S
        rw [(UniversalEnvelopingAlgebra.ι K).map_lie, Ring.lie_def, sub_smul, mul_smul, mul_smul]
        exact hh }
  have hle : LieSubalgebra.lieSpan K L (Set.range (generatorBasis H Δ).e) ≤ T := by
    apply LieSubalgebra.lieSpan_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hx i
  exact hle y.property

/-- Exact Cartan weight and positive relations modulo a submodule imply all Borel relations there. -/
theorem borel_relation_mod_of_weight (S : Submodule R M) (ν : H →ₗ[K] K)
    {x : M} (hx : x ∈ weightSpace H Δ μ π ν)
    (hpos : ∀ y : nPos H Δ, UniversalEnvelopingAlgebra.ι K (y : L) • x ∈ S)
    (b : bPos H Δ) :
    UniversalEnvelopingAlgebra.ι K (b : L) • x - borelCharacter H Δ (μ+ν) π b • x ∈ S := by
  obtain ⟨⟨h,y⟩,rfl⟩ := (BGG.Lie.Triangular.borelEquiv (generatorBasis H Δ)).surjective b
  have hh := hx h
  change UniversalEnvelopingAlgebra.ι K (h : L) • x =
    (weight H Δ μ π h + algebraMap K R (ν h)) • x at hh
  have he : borelCharacter H Δ (μ+ν) π
      (BGG.Lie.Triangular.borelEquiv (generatorBasis H Δ) (h,y)) =
      weight H Δ μ π h + algebraMap K R (ν h) := by
    change weight H Δ (μ+ν) π
      (BGG.Lie.Triangular.cartanProjection (generatorBasis H Δ)
        (BGG.Lie.Triangular.borelEquiv (generatorBasis H Δ) (h,y))) = _
    rw [BGG.Lie.Triangular.cartanProjection_borelEquiv]
    simp only [weight_apply, LinearMap.add_apply, map_add]
    ring
  rw [he]
  change UniversalEnvelopingAlgebra.ι K ((h : L)+(y : L)) • x - _ ∈ S
  rw [map_add, add_smul, hh, add_sub_cancel_left]
  exact hpos y

/-- An actual vector highest modulo the parameter square satisfies the difference
of its two deformed central-character equations modulo that same square. -/
theorem central_character_difference_mem_parameter_sq (ν : H →ₗ[K] K)
    {x : M} (hx : x ∈ weightSpace H Δ μ π ν)
    (he : ∀ i, ∃ y : M, π^2 • y =
      UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).e i) • x)
    (z : Subalgebra.center K U) :
    (cartanEvaluation H Δ μ π (Center.harishChandraProjection H Δ z.val) -
      cartanEvaluation H Δ (μ+ν) π (Center.harishChandraProjection H Δ z.val)) • x ∈
        parameterPowerSubmodule H Δ μ 2 := by
  let S := parameterPowerSubmodule H Δ μ 2
  have hS : ∀ u : U, ∀ v ∈ S, u • v ∈ S :=
    fun u v hv => smul_mem_parameterPowerSubmodule H Δ μ 2 u hv
  have hp := positive_relation_mod_of_generators H Δ μ S hS x he
  have hb := borel_relation_mod_of_weight H Δ μ S ν hx hp
  have hz := central_relation_mod H Δ (μ+ν) π S hS x hb z
  rw [central_smul H Δ μ π z, ← sub_smul] at hz
  exact hz

/-- A nonzero first-order scalar cannot kill a vector with nonzero reduction modulo
parameter square. Both its constant and linear coefficients are checked. -/
theorem linear_parameter_smul_not_mem_sq (a b : K) (hb : b ≠ 0)
    {x : M} (hx : localEvaluate H Δ μ x ≠ 0) :
    (algebraMap K R a + π * algebraMap K R b) • x ∉ parameterPowerSubmodule H Δ μ 2 := by
  intro hy
  obtain ⟨y,hy⟩ := (mem_parameterPowerSubmodule H Δ μ 2 _).mp hy
  have he := congrArg (localEvaluate H Δ μ) hy
  simp only [localEvaluate_smul, map_pow, localEval_parameter, zero_pow (by omega : 2 ≠ 0),
    zero_smul, map_add, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply, zero_mul, add_zero] at he
  have ha : a = 0 := (smul_eq_zero.mp he.symm).resolve_right hx
  subst a
  simp only [map_zero, zero_add, pow_two, mul_smul] at hy
  have hc : π • y = algebraMap K R b • x :=
    (smul_right_injective M (localParameter_irreducible K).ne_zero) hy
  have hr := congrArg (localEvaluate H Δ μ) hc
  simp only [localEvaluate_smul, localEval_parameter, zero_smul, AlgHom.commutes, Algebra.algebraMap_self_apply] at hr
  exact ((smul_eq_zero.mp hr.symm).resolve_right hx) |> hb
end BGG.Jantzen.Deformation




