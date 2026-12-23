import BGG.Weight.FiniteModuleCharacter
import BGG.Weight.FiniteReflection
import BGG.Center.DominantOrbit
import BGG.Lie.FiniteRepresentationCartan
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! The integral weight lattice and its integral group ring, embedded in
the group ring of the full space of weights. Every occurring weight of
a finite-dimensional representation is integral. -/
set_option Elab.async false
noncomputable section
namespace BGG.FiniteCharacter
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open scoped TensorProduct
local notation "W" => RootPairing.weylGroup (rootSystem H)


def integralLattice : AddSubgroup (Wt) where
  carrier := {μ | Center.IntegralWeight H Δ μ}
  zero_mem' := fun _ => ⟨0,by simp⟩
  add_mem' := by
    intro μ ν hμ hν i
    obtain ⟨m,hm⟩ := hμ i
    obtain ⟨n,hn⟩ := hν i
    exact ⟨m+n,by rw [LinearMap.add_apply,hm,hn,Int.cast_add]⟩
  neg_mem' := by
    intro μ hμ i
    obtain ⟨n,hn⟩ := hμ i
    exact ⟨-n,by rw [LinearMap.neg_apply,hn,Int.cast_neg]⟩

local notation "Λ" => integralLattice H Δ

theorem mem_lattice (μ : Wt) : μ ∈ (Λ) ↔ Center.IntegralWeight H Δ μ := Iff.rfl

theorem lattice_weyl (g : W) (μ : Wt) :
    g • μ ∈ (Λ) ↔ μ ∈ (Λ) := by
  let r : Center.simpleReflectionGroup H Δ :=
    ⟨g.val,by rw [Center.simpleReflectionGroup_eq_weylGroup]; exact g.property⟩
  exact Center.integralWeight_weyl_iff H Δ r μ

def latticeAction (g : W) : (Λ) ≃+ (Λ) where
  toFun μ := ⟨g • μ.val,(lattice_weyl H Δ g μ.val).mpr μ.property⟩
  invFun μ := ⟨g⁻¹ • μ.val,(lattice_weyl H Δ g⁻¹ μ.val).mpr μ.property⟩
  left_inv μ := Subtype.ext (inv_smul_smul g μ.val)
  right_inv μ := Subtype.ext (smul_inv_smul g μ.val)
  map_add' μ ν := Subtype.ext (smul_add g μ.val ν.val)

def inclusion : AddMonoidAlgebra ℤ (Λ) →+* AddMonoidAlgebra ℤ (Wt) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (Λ).subtype

theorem inclusion_injective : Function.Injective (inclusion H Δ) :=
  AddMonoidAlgebra.mapDomain_injective (Λ).subtype_injective

theorem inclusion_exp (μ : Λ) : inclusion H Δ (exp μ) = exp μ.val :=
  AddMonoidAlgebra.mapDomain_single

theorem inclusion_coeff (a : AddMonoidAlgebra ℤ (Λ)) (μ : Λ) :
    (inclusion H Δ a).coeff μ.val = a.coeff μ := by
  change (Finsupp.mapDomain (Λ).subtype a.coeff) ((Λ).subtype μ) = _
  exact Finsupp.mapDomain_apply_of_injective (Λ).subtype_injective _ _

variable {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [Module.Finite K M]

theorem weight_integral (μ : Wt) (x : M) (hx : x ≠ 0)
    (hw : ∀ t : H, ⁅t,x⁆ = μ t • x) : μ ∈ (Λ) := by
  intro i
  obtain ⟨j,hj⟩ := FiniteRepresentationSl2.exists_primitive_above
    ((generatorBasis H Δ).sl2 i) hx (hw ((generatorBasis H Δ).h' i))
  obtain ⟨n,hn⟩ := hj.exists_nat
  refine ⟨(n:ℤ)-2*j,?_⟩
  push_cast
  exact eq_sub_of_add_eq hn

theorem outside_lattice (μ : Wt) (hμ : μ ∉ (Λ)) :
    weightCharacter (M:=M) μ = 0 := by
  have he : (LieModule.weightSpace M μ).toSubmodule = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    by_contra hn
    exact hμ (weight_integral H Δ μ x hn ((LieModule.mem_weightSpace μ x).mp hx))
  change finrank K (LieModule.weightSpace M μ).toSubmodule = 0
  rw [he]
  simp

end BGG.FiniteCharacter
