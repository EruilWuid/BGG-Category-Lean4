import BGG.Weight.IntegralRootBase
import BGG.Verma.NonintegralDominant
import BGG.Weight.DotBruhat

/-! Testing a shifted weight on the simple coroots of the actual integral subsystem (§3.5). -/
set_option Elab.async false
noncomputable section
namespace BGG.Weight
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
local notation "Φ" => rootSystem H
local notation "ρ" => Center.rho H Δ
local notation "c" => RootPairing.coroot (Φ)
local notation "leW" => WeightLE (k := K) (fun i : Δ.support => RootPairing.root (Φ) i)
variable (lam : H →ₗ[K] K)
local notation "I" => {a : H.root // IntegralRoot H lam a}
local notation "B" => integralAmbientBase H Δ lam
local notation "P" => integralRootPairing H lam

/-- The shift by rho is integral on every root. -/
theorem rho_integral_root (a : H.root) : IntegralRoot H (ρ) a := by
  have hb (j : H.root) (hj : j ∈ Δ.support) : IntegralRoot H (ρ) j := by
    let i : Δ.support := ⟨j,hj⟩
    have hc : c j = (generatorBasis H Δ).h' i := (Subtype.ext (generatorBasis_h H Δ i)).symm
    exact ⟨1,by rw [hc,Center.rho_coroot,Int.cast_one]⟩
  apply Δ.induction_reflect a
  · exact fun i hi => integralRoot_reflection H (ρ) hi hi
  · exact hb
  · exact fun i j hi hj => integralRoot_reflection H (ρ) (hb j hj) hi

theorem integral_add_rho (a : H.root) :
    IntegralRoot H (lam + ρ) a ↔ IntegralRoot H lam a := by
  obtain ⟨m,hm⟩ := rho_integral_root H Δ a
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n-m,by rw [Int.cast_sub,← hn,LinearMap.add_apply,hm,add_sub_cancel_right]⟩
  · rintro ⟨n,hn⟩
    exact ⟨n+m,by rw [LinearMap.add_apply,hm,hn,Int.cast_add]⟩

/-- The positive subsystem roots have positive subsystem coroots. -/
theorem integral_pos_flip (a : I) (ha : (B).IsPos a) : (B).flip.IsPos a := by
  refine ha.induction_on_reflect (p := fun x => (B).IsPos x → (B).flip.IsPos x)
    (fun i hi _ => (B).flip.isPos_of_mem_support hi) ?_ ha
  intro i j ih hj hp
  have hij : i ≠ j := by
    rintro rfl
    have hh := (B).height_reflectionPerm_self i
    change (B).height ((P).reflectionPerm i i) = -(B).height i at hh
    rw [RootPairing.Base.isPos_iff,hh,(B).height_one_of_mem_support hj] at hp
    omega
  by_cases he : (P).reflectionPerm j i = j
  · rw [he]
    exact (B).flip.isPos_of_mem_support hj
  have hi : (B).IsPos i := by simpa using hp.reflectionPerm hj he
  exact (ih hi).reflectionPerm hj hij

/-- Additive properties propagate from the simple integral coroots to the positive ones. -/
theorem integral_sign_induction (p : K → Prop) (hp : ∀ x y, p x → p y → p (x+y))
    (hb : ∀ i ∈ (B).support, p ((lam + ρ) (c i.val)))
    (a : H.root) (ha : Δ.IsPos a) (hi : IntegralRoot H lam a) :
    p ((lam + ρ) (c a)) := by
  let t : I := ⟨a,hi⟩
  have ht := integral_pos_flip H Δ lam t ((integralAmbientBase_isPos_iff H Δ lam t).mpr ha)
  change p ((lam + ρ) ((P).coroot t))
  apply ht.induction_on_add (p := fun x => p ((lam + ρ) ((P).coroot x)))
  · exact hb
  · intro i j k hsum hi hj
    change (P).coroot k = (P).coroot i + (P).coroot j at hsum
    rw [hsum,map_add]
    exact hp _ _ hi (hb j hj)

/-- No positive integral value occurs at a positive shifted coroot. -/
def ShiftedAntidominant : Prop :=
  ∀ a : H.root, Δ.IsPos a → ∀ n : ℕ, 0 < n → (lam + ρ) (c a) ≠ (n:K)

theorem antidominant_iff_simple_nonpos :
    ShiftedAntidominant H Δ lam ↔
      ∀ i ∈ (B).support, ∃ n : ℕ, (lam + ρ) (c i.val) = -(n:K) := by
  constructor
  · intro h i hi
    obtain ⟨z,hz⟩ := (integral_add_rho H Δ lam i.val).mpr i.property
    have hle : z ≤ 0 := by
      by_contra! hn
      have hp := (integralAmbientBase_isPos_iff H Δ lam i).mp ((B).isPos_of_mem_support hi)
      exact h i hp z.toNat (by omega) (by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg hn.le])
    exact ⟨(-z).toNat,by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg,neg_neg]⟩
  · intro h a ha n hn he
    have hi := (integral_add_rho H Δ lam a).mp ⟨n,by simpa using he⟩
    obtain ⟨m,hm⟩ := integral_sign_induction H Δ lam (fun x => ∃ n : ℕ, x = -(n:K))
      (by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩; exact ⟨i+j,by rw [Nat.cast_add]; ring⟩) h a ha hi
    have hz : (n:ℤ) = -(m:ℤ) := by exact_mod_cast he.symm.trans hm
    omega

theorem dominant_iff_simple_nonneg :
    Verma.ShiftedDominant H Δ lam ↔
      ∀ i ∈ (B).support, ∃ n : ℕ, (lam + ρ) (c i.val) = (n:K) := by
  constructor
  · intro h i hi
    obtain ⟨z,hz⟩ := (integral_add_rho H Δ lam i.val).mpr i.property
    have hp := (integralAmbientBase_isPos_iff H Δ lam i).mp ((B).isPos_of_mem_support hi)
    have hn : 0 ≤ z := le_of_not_gt (fun hneg => h i hp z hneg hz)
    exact ⟨z.toNat,by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg hn]⟩
  · intro h a ha n hn he
    have hi := (integral_add_rho H Δ lam a).mp ⟨n,he⟩
    obtain ⟨m,hm⟩ := integral_sign_induction H Δ lam (fun x => ∃ n : ℕ, x = (n:K))
      (by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩; exact ⟨i+j,(Nat.cast_add _ _).symm⟩) h a ha hi
    have hz : n = (m:ℤ) := by exact_mod_cast he.symm.trans hm
    omega

end BGG.Weight
