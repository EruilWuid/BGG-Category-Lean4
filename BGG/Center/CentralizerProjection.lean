import BGG.Center.CartanAdjointCoefficients
import BGG.Verma.ShapovalovElement

/-! The intrinsic extension of the Harish-Chandra map to the degree-zero
subalgebra. The projection is multiplicative when the right factor
centralizes the Cartan subalgebra. -/
set_option Elab.async false
noncomputable section
namespace BGG.Center.CartanCentralizer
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

open BGG.PBW BGG.Verma
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "UB" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "UH" => UniversalEnvelopingAlgebra K H
local notation "W" => PBW.OrderedWord (finrank K (nNeg H Δ))
local notation "N" => envelopingMap (LieSubalgebra.incl (nNeg H Δ))
local notation "B" => envelopingMap (LieSubalgebra.incl (bPos H Δ))
local notation "I" => envelopingMap (LieSubalgebra.incl H)
local notation "b" => orderedMonomialBasis (negativeRootBasis H Δ)
local notation "π" => harishChandraProjection H Δ
local notation "c" => vermaCoefficientPolynomial H Δ
local notation "ι" => UniversalEnvelopingAlgebra.ι K

local notation "L₊" => positiveRelationIdeal H Δ


/-- The adjoint zero-weight subalgebra. -/
def zeroPart : Subalgebra K U := Subalgebra.centralizer K (Set.range fun h : H => ι (h:L))

omit [CharZero K] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L] in
theorem mem_zeroPart_iff (z : U) :
    z ∈ zeroPart H ↔ ∀ h : H, ⁅ι (h:L),z⁆ = 0 := by
  rw [zeroPart,Subalgebra.mem_centralizer_iff]
  constructor
  · exact fun he h => sub_eq_zero.mpr (he _ (Set.mem_range_self h))
  · rintro he _ ⟨h,rfl⟩
    exact sub_eq_zero.mp (he h)

omit [CharZero K] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L] in
theorem center_le : Subalgebra.center K U ≤ zeroPart H :=
  Subalgebra.center_le_centralizer K _

include Δ in
theorem cartan_mem (x : UH) : I x ∈ zeroPart H :=
  (mem_zeroPart_iff H _).mpr fun h => cartanEnveloping_commutator H Δ h x

theorem exists_cartan_remainder (z : zeroPart H) :
    ∃ u : UH, z.val - I u ∈ L₊ := by
  let e := emptyWord H Δ
  have he : universalVermaCoefficients H Δ z.val = Finsupp.single e (c e z.val) := by
    apply Finsupp.ext
    intro w
    change c w z.val = _
    by_cases hw : w = e
    · rw [hw,Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hw]
      exact coefficient_vanishes H Δ ((mem_zeroPart_iff H z.val).mp z.property) w hw
  let u := cartanPolynomialInverse H Δ (c e z.val)
  have ht : universalLowerBorelLift H Δ z.val = envelopingMap (cartanToLowerBorel H Δ) u := by
    change Finsupp.lsum K (lowerCoefficientTerm H Δ) (universalVermaCoefficients H Δ z.val) = _
    rw [he,Finsupp.lsum_single]
    change envelopingMap (negativeToLowerBorel H Δ) (b e) *
      envelopingMap (cartanToLowerBorel H Δ) u = _
    have hb : b e = 1 := by rw [orderedMonomialBasis_apply];rfl
    rw [hb,map_one,one_mul]
  have hm := sub_universalLowerBorelLift_mem_positive H Δ z.val
  rw [ht,enveloping_cartanToLowerBorel] at hm
  exact ⟨u,hm⟩

theorem cartan_remainder (z : zeroPart H) : z.val - I (π z.val) ∈ L₊ := by
  obtain ⟨u,hu⟩ := exists_cartan_remainder H Δ z
  have he := positiveRelationIdeal_projection_zero H Δ hu 1
  rw [one_mul,map_sub,harishChandraProjection_cartan,sub_eq_zero] at he
  rwa [he]

theorem right_cartan (x : U) (u : UH) : π (x * I u) = π x * u := by
  let f := BGG.Lie.Triangular.cartanToBorel (generatorBasis H Δ)
  have he := PBWProjection.projection_right (N) (B) augmentation (borelCartanEnveloping H Δ)
    (Enveloping.negativeBorelPBWEquiv H Δ) (Enveloping.negativeBorelPBWEquiv_tmul H Δ)
    x (envelopingMap f u)
  dsimp only [f] at he
  rw [envelopingBorel_cartan,borelCartanEnveloping_cartan] at he
  exact he

theorem right_zeroPart (x : U) (z : zeroPart H) : π (x*z.val) = π x * π z.val := by
  have he := positiveRelationIdeal_projection_zero H Δ (cartan_remainder H Δ z) x
  rw [mul_sub,map_sub,right_cartan,sub_eq_zero] at he
  exact he

def projection : zeroPart H →ₐ[K] UH where
  toFun z := π z.val
  map_one' := harishChandraProjection_one H Δ
  map_mul' x z := right_zeroPart H Δ x.val z
  map_zero' := map_zero (π)
  map_add' x z := map_add (π) x.val z.val
  commutes' r := by
    change π (algebraMap K U r) = _
    rw [Algebra.algebraMap_eq_smul_one,map_smul,harishChandraProjection_one,Algebra.algebraMap_eq_smul_one]

theorem projection_center (z : Subalgebra.center K U) :
    projection H Δ ⟨z.val,center_le H z.property⟩ = harishChandraHom H Δ z := rfl

theorem projection_surjective : Function.Surjective (projection H Δ) :=
  fun x => ⟨⟨I x,cartan_mem H Δ x⟩,harishChandraProjection_cartan H Δ x⟩

theorem kernel_iff (z : zeroPart H) :
    z ∈ RingHom.ker (projection H Δ) ↔ z.val ∈ L₊ := by
  change π z.val = 0 ↔ _
  constructor
  · intro h
    simpa only [h,map_zero,sub_zero] using cartan_remainder H Δ z
  · intro h
    simpa only [one_mul] using positiveRelationIdeal_projection_zero H Δ h 1

end BGG.Center.CartanCentralizer
