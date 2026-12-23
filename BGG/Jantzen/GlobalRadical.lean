import BGG.Jantzen.ActualSum
import BGG.Jantzen.LayerForms

/-! The exact global radical criterion for actual divided Jantzen forms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular IsLocalRing
open scoped Classical TensorProduct
attribute [local instance] Verma.lieRingModule Verma.lieModule
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)
local notation "R" => LocalRing K
local notation "π" => localParameter K
local notation "M" => LocalSpace H Δ μ
local notation "B" => form H Δ μ π
local notation "U" => UniversalEnvelopingAlgebra K L
local instance : RingHomSurjective (residue R) := ⟨residue_surjective⟩

/-- The intrinsic full-dual lattice is precisely the actual divisibility lattice. -/
theorem full_mem_lattice_iff (i : ℕ) (x : M) :
    x ∈ BGG.Jantzen.lattice (N := Module.Dual R M) B π i ↔ x ∈ coefficientLattice H Δ μ i :=
  BGG.Jantzen.mem_dual_lattice_iff B π i x

/-- A vector belongs to a submodule whenever all its actual PBW weight projections do. -/
theorem mem_of_originalWeightProjection (Q : Submodule K (Verma.Space H Δ μ))
    (x : Verma.Space H Δ μ)
    (hx : ∀ ν, (originalWeightProjection H Δ μ ν x : Verma.Space H Δ μ) ∈ Q) : x ∈ Q := by
  let b := Verma.monomialBasis H Δ μ
  let S := (b.repr x).support.image (fun w => negativeWordWeight H Δ w.val)
  let P : Verma.Space H Δ μ →ₗ[K] Verma.Space H Δ μ :=
    ∑ ν ∈ S, (LieModule.weightSpace (Verma.Space H Δ μ) (μ+ν)).toSubmodule.subtype.comp
      (originalWeightProjection H Δ μ ν)
  have hp (w) (hw : w ∈ (b.repr x).support) : P (b w) = b w := by
    have hs : negativeWordWeight H Δ w.val ∈ S := Finset.mem_image.mpr ⟨w,hw,rfl⟩
    simp only [P, LinearMap.sum_apply, LinearMap.comp_apply, Submodule.subtype_apply]
    change (∑ ν ∈ S, (originalWeightProjection H Δ μ ν (Verma.monomialBasis H Δ μ w) : Verma.Space H Δ μ)) = Verma.monomialBasis H Δ μ w
    simp only [originalWeightProjection_monomial]
    simp [hs]
  have he : (∑ w ∈ (b.repr x).support, (b.repr x) w • b w) = x := b.linearCombination_repr x
  have hPx : P x = x := by
    conv_lhs => rw [← he]
    rw [map_sum]
    simp only [map_smul]
    rw [show (∑ w ∈ (b.repr x).support, (b.repr x) w • P (b w)) =
      ∑ w ∈ (b.repr x).support, (b.repr x) w • b w by
        apply Finset.sum_congr rfl; intro w hw; rw [hp w hw]]
    exact he
  rw [← hPx]
  simp only [P, LinearMap.sum_apply, LinearMap.comp_apply, Submodule.subtype_apply]
  exact Q.sum_mem (fun ν hν => hx ν)

/-- Vanishing against the full ith lattice forces every reduced weight projection into the next layer. -/
theorem radical_weightProjection (i : ℕ) (x : BGG.Jantzen.lattice (N := Module.Dual R M) B π i)
    (hx : ∀ y : BGG.Jantzen.lattice (N := Module.Dual R M) B π i, π^(i+1) ∣ B x y)
    (ν : H →ₗ[K] K) :
    (originalWeightProjection H Δ μ ν (localEvaluate H Δ μ x) : Verma.Space H Δ μ) ∈
      reducedFiltration H Δ μ (i+1) := by
  let W := weightSpace H Δ μ π ν
  let f : LinearMap.BilinForm R W := weightForm H Δ μ π ν
  let xp : BGG.Jantzen.lattice (N := Module.Dual R W) f π i :=
    ⟨weightProjection H Δ μ π ν x, weightProjection_mem_lattice H Δ μ ν i
      ((full_mem_lattice_iff H Δ μ i x).mp x.property)⟩
  have hs : LinearMap.IsSymm f := ⟨fun v w => form_symmetric H Δ μ π v w⟩
  have hr := (BGG.Jantzen.radical_lift_iff (weightBasis H Δ μ π ν) f hs
    (local_weightAdjoint_injective H Δ μ ν) π (localParameter_irreducible K) i xp).mp
    (show ∀ y : BGG.Jantzen.lattice (N := Module.Dual R W) f π i,
      π^(i+1) ∣ f xp y from by
        intro y
        have hy : (y.val : M) ∈ BGG.Jantzen.lattice (N := Module.Dual R M) B π i :=
          (full_mem_lattice_iff H Δ μ i _).mpr ((weight_mem_lattice_iff H Δ μ ν y.val i).mp y.property)
        have hh := hx ⟨y.val,hy⟩
        change π^(i+1) ∣ B (weightProjection H Δ μ π ν x) y.val
        rw [form_symmetric]
        change π^(i+1) ∣ weightForm H Δ μ π ν y.val (weightProjection H Δ μ π ν x)
        rw [form_weightProjection, form_symmetric]
        exact hh)
  have hm : residueWeightEquiv H Δ μ ν (BGG.Jantzen.reduce xp.val) ∈
      reducedWeightFiltration H Δ μ ν (i+1) := by
    rw [← filtration_weight_comparison]
    exact Submodule.mem_map.mpr ⟨_,hr,rfl⟩
  rw [residueWeightEquiv_reduce] at hm
  change (weightEvaluate H Δ μ ν (weightProjection H Δ μ π ν x) : Verma.Space H Δ μ) ∈ reducedFiltration H Δ μ (i+1) at hm
  rw [weightEvaluate_projection] at hm
  exact hm

/-- The global divided form has exactly the next actual reduced layer as its radical on lifts. -/
theorem global_radical_lift_iff (i : ℕ)
    (x : BGG.Jantzen.lattice (N := Module.Dual R M) B π i) :
    (∀ y : BGG.Jantzen.lattice (N := Module.Dual R M) B π i, π^(i+1) ∣ B x y) ↔
      localEvaluate H Δ μ x ∈ reducedFiltration H Δ μ (i+1) := by
  constructor
  · intro hx
    exact mem_of_originalWeightProjection H Δ μ ((reducedFiltration H Δ μ (i+1)).restrictScalars K)
      _ (radical_weightProjection H Δ μ i x hx)
  · intro hx y
    obtain ⟨z,hz,hzx⟩ := Submodule.mem_map.mp hx
    have he : localEvaluate H Δ μ ((x : M)-z) = 0 := by rw [map_sub,hzx,sub_self]
    obtain ⟨w,hw⟩ := (localEvaluate_eq_zero_iff H Δ μ _).mp he
    have hy := ((full_mem_lattice_iff H Δ μ i y).mp y.property) w
    obtain ⟨a,ha⟩ := hy
    have hwv : π^(i+1) ∣ B (π • w) y := by
      refine ⟨a,?_⟩
      rw [LinearMap.map_smul₂, smul_eq_mul, form_symmetric, ha, pow_succ]
      ring
    have hde : (x : M) = z + π • w := by rw [hw]; abel
    rw [hde,LinearMap.map_add₂]
    exact dvd_add (hz y) hwv

end BGG.Jantzen.Deformation
