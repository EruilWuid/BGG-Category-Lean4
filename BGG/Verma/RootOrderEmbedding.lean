import BGG.Verma.RootEmbeddingDensity
import BGG.Verma.RootCosetSocle

/-! Humphreys §§4.5--4.7. A root is primitive in the root lattice.
Consequently the root-order hypothesis alone implies the integral wall
condition for arbitrary highest weights. -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma
open Module LieAlgebra.IsKilling BGG.Weight BGG.Lie.RootTriangular
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "Φ" => rootSystem H
local notation "Wt" => H →ₗ[K] K
local notation "ρ" => Center.rho H Δ
local notation "dot" => Center.dotAction H Δ
local notation "ref" => RootPairing.Equiv.reflection (rootSystem H)
local notation "leW" => WeightLE (k:=K) (fun i : Δ.support => RootPairing.root (rootSystem H) i)
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

theorem lattice_coordinate (i : Δ.support) (x : Wt) (hx : x ∈ rootLattice H) :
    ∃ n : ℤ, Δ.toWeightBasis.coord i x = (n:K) := by
  have hs : x ∈ Submodule.span ℤ ((Φ).root '' Δ.support) := by
    rw [Δ.span_int_root_support]
    change x ∈ (Submodule.span ℤ (Set.range (Φ).root)).toAddSubgroup
    rw [Submodule.span_int_eq_addSubgroupClosure]
    exact hx
  clear hx
  induction hs using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,hj,rfl⟩ := hy
    let a : Δ.support := ⟨j,hj⟩
    change ∃ n : ℤ, Δ.toWeightBasis.coord i ((Φ).root a) = (n:K)
    refine ⟨if a = i then 1 else 0,?_⟩
    rw [← RootPairing.Base.toWeightBasis_apply]
    simp only [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
    split_ifs <;> simp_all
  | zero => exact ⟨0,by simp⟩
  | add y z _ _ h g =>
    obtain ⟨n,hn⟩ := h
    obtain ⟨m,hm⟩ := g
    exact ⟨n+m,by rw [map_add,hn,hm,Int.cast_add]⟩
  | smul z y _ h =>
    obtain ⟨m,hm⟩ := h
    exact ⟨z*m,by rw [map_zsmul,hm,← Int.cast_smul_eq_zsmul K,smul_eq_mul,Int.cast_mul]⟩

include Δ in
theorem primitive_root (c : K) (a : H.root) (hc : c • (Φ).root a ∈ rootLattice H) :
    ∃ n : ℤ, c = (n:K) := by
  have step (i j : H.root) (h : c • (Φ).root ((Φ).reflectionPerm i j) ∈ rootLattice H) :
      c • (Φ).root j ∈ rootLattice H := by
    have e := rootLattice_weightEquiv_mem H (ref i) h
    rw [map_smul, RootPairing.Equiv.reflection_weightEquiv,← RootPairing.root_reflectionPerm,
        RootPairing.reflectionPerm_self] at e
    exact e
  revert hc
  apply Δ.induction_reflect a
  · intro j ih h
    exact ih (step j j h)
  · intro j hj h
    let i : Δ.support := ⟨j,hj⟩
    obtain ⟨n,hn⟩ := lattice_coordinate H Δ i _ h
    refine ⟨n,?_⟩
    change Δ.toWeightBasis.coord i (c • (Φ).root i) = _ at hn
    rw [← RootPairing.Base.toWeightBasis_apply, map_smul] at hn
    simpa only [Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same,smul_eq_mul,mul_one] using hn
  · intro j i ih _ h
    exact ih (step i j h)

variable [IsAlgClosed K]

theorem wall_of_reflection_le (lam : Wt) (a : H.root) (ha : Δ.IsPos a)
    (hle : leW (dot (ref a) lam) lam) :
    ∃ n : ℕ, (lam + ρ) ((Φ).coroot a) = (n : K) := by
  have he := coset_eq_of_weightLE H Δ hle
  have hL : lam - dot (ref a) lam ∈ rootLattice H :=
    (QuotientAddGroup.eq_zero_iff _).mp (show rootCosetOf H (lam - dot (ref a) lam) = 0 by
      rw [map_sub,he,sub_self])
  rw [rootDotWeight_eq,sub_sub_cancel] at hL
  obtain ⟨z,hz⟩ := primitive_root H Δ _ a hL
  have hznonneg : 0 ≤ z := by
    by_contra! hzneg
    have hc : (((-z).toNat : ℕ) : K) = -(z : K) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg]
    have hrev : WeightLE (k := K) (fun i : Δ.support => (rootSystem H).root i) lam
        (Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) a) lam) := by
      apply weightLE_of_sub_eq_nat_root H Δ a ha (-z).toNat
      rw [rootDotWeight_eq,hz,hc]
      module
    have he := weightLE_antisymm Δ.linearIndepOn_root hle hrev
    rw [rootDotWeight_eq,hz] at he
    have hs : (z : K) • (rootSystem H).root a = 0 := sub_eq_self.mp he
    have hz0 : (z : K) = 0 := (smul_eq_zero.mp hs).resolve_right ((rootSystem H).ne_zero a)
    have hzint : z = 0 := by exact_mod_cast hz0
    omega
  refine ⟨z.toNat, ?_⟩
  rw [hz,← Int.toNat_of_nonneg hznonneg]
  norm_cast

/-- The order form of Verma's theorem without any global integrality hypothesis. -/
theorem embeds_root_of_le (lam : Wt) (a : H.root) (ha : Δ.IsPos a)
    (hle : leW (dot (ref a) lam) lam) : Embeds H Δ (dot (ref a) lam) lam := by
  obtain ⟨n,hn⟩ := wall_of_reflection_le H Δ lam a ha hle
  exact embeds_rootDot_of_nat H Δ lam a ha n hn

end BGG.Verma
