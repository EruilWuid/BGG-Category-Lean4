import BGG.Lie.BorelFlag
import BGG.Verma.TensorIdentityUniversal

/-! A first-order Jordan extension of a Borel character, as in §3.1. -/
noncomputable section
namespace BGG.BorelJordan
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "B" => bPos H Δ
local notation "UB" => UniversalEnvelopingAlgebra K (B)
local notation "χ" => Verma.borelCharacter H Δ
local notation "C" => BorelFlag.CharacterSpace H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable (μ ν : H →ₗ[K] K)

/-- A two-dimensional Borel representation with infinitesimal direction ν. -/
def action : B →ₗ⁅K⁆ Module.End K (K × K) where
  toFun x :=
    { toFun := fun v => (χ μ x * v.1 + χ ν x * v.2, χ μ x * v.2)
      map_add' := by intros; ext <;> simp <;> ring
      map_smul' := by intros; ext <;> simp <;> ring }
  map_add' := by intros; ext <;> simp
  map_smul' := by intros; ext <;> simp
  map_lie' := by
    intro x y
    apply LinearMap.ext
    rintro ⟨s,t⟩
    ext <;> simp [LieHom.map_lie, Ring.lie_def,Module.End.mul_apply] <;> ring

/-- A separate carrier records the two parameters of the action. -/
def Plane (_Δ : (rootSystem H).Base) (_μ _ν : H →ₗ[K] K) := K × K

instance planeAdd : AddCommGroup (Plane H Δ μ ν) := inferInstanceAs (AddCommGroup (K × K))
instance planeField : Module K (Plane H Δ μ ν) := inferInstanceAs (Module K (K × K))
instance planeModule : Module UB (Plane H Δ μ ν) := envelopingModule (action H Δ μ ν)
instance planeTower : IsScalarTower K UB (Plane H Δ μ ν) :=
  envelopingModule_isScalarTower (action H Δ μ ν)

instance planeFinite : Module.Finite K (Plane H Δ μ ν) := inferInstanceAs (Module.Finite K (K × K))

theorem plane_dim : finrank K (Plane H Δ μ ν) = 2 := by
  change finrank K (K × K) = 2
  simp [finrank_prod]

def pair (s t : K) : Plane H Δ μ ν := (s,t)

theorem iota_pair (x : B) (s t : K) :
    UniversalEnvelopingAlgebra.ι K x • pair H Δ μ ν s t =
      pair H Δ μ ν (χ μ x * s + χ ν x * t) (χ μ x * t) :=
  envelopingModule_ι_smul (action H Δ μ ν) x (s,t)

theorem iota_line (x : B) (s : K) :
    UniversalEnvelopingAlgebra.ι K x • (show C μ from s) = (show C μ from χ μ x * s) := by
  change CharacterQuotient.character (χ μ) (UniversalEnvelopingAlgebra.ι K x) * s = _
  rw [CharacterQuotient.character_iota]

def inj : C μ →ₗ[UB] Plane H Δ μ ν := by
  let i : C μ →ₗ[K] Plane H Δ μ ν := LinearMap.inl K K K
  refine Induction.linearOfIota i ?_
  intro x s
  change pair H Δ μ ν (UniversalEnvelopingAlgebra.ι K x • s) 0 =
    UniversalEnvelopingAlgebra.ι K x • pair H Δ μ ν s 0
  rw [iota_pair, iota_line]
  simp only [mul_zero,add_zero]

def proj : Plane H Δ μ ν →ₗ[UB] C μ := by
  let p : Plane H Δ μ ν →ₗ[K] C μ := LinearMap.snd K K K
  refine Induction.linearOfIota p ?_
  intro x v
  obtain ⟨s,t⟩ := v
  change p (UniversalEnvelopingAlgebra.ι K x • pair H Δ μ ν s t) =
    UniversalEnvelopingAlgebra.ι K x • (show C μ from t)
  rw [iota_pair, iota_line]
  rfl

theorem short_exact : Function.Injective (inj H Δ μ ν) ∧ Function.Surjective (proj H Δ μ ν) ∧
    Function.Exact (inj H Δ μ ν) (proj H Δ μ ν) := by
  refine ⟨fun a b hab => congrArg Prod.fst hab, fun t => ⟨pair H Δ μ ν 0 t,rfl⟩, ?_⟩
  rintro ⟨s,t⟩
  change (t : K) = 0 ↔ ∃ a : K, (a, (0:K)) = (s,t)
  exact ⟨fun ht => ⟨s,by rw [ht]⟩,by rintro ⟨a,ha⟩; exact (congrArg Prod.snd ha).symm⟩

end BGG.BorelJordan
