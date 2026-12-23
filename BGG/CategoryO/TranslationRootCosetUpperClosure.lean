import BGG.CategoryO.TranslationRootCosetFaceStabilizer
import BGG.CategoryO.TranslationRootCosetSurvival

/-! The actual upper-closure criterion for arbitrary compatible weights. -/

noncomputable section

namespace BGG.TranslationRootCosetUpperClosure

open CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open TranslationFunctors TranslationIntegralEquivalence TranslationRootCosetFacet
open TranslationRootCosetFaceSign TranslationRootCosetSurvival
open Weight Weight.RationalIntegralSubsystem Verma.FiniteSimpleRationalNorm

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam mu : H →ₗ[K] K)

local notation "ρ" => Center.rho H Δ
local notation "ξ" => lam + Center.rho H Δ
local notation "P" => system H (lam + Center.rho H Δ)
local notation "G" => rootCosetStabilizer H (lam + Center.rho H Δ)
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "rootOrder" => WeightLE (k := K) (fun i : Δ.support => RootPairing.root (rootSystem H) i)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

/-- Forget the root-coset constraint on an actual integral-group element. -/
def label (g : G) : W := ⟨g.val,g.property.1⟩

/-- On the transported face, no positive coroot with strictly positive integral
source value may become zero on the target in its upper closure. -/
def upperWalls (g : G) : Prop :=
  ∀ a : H.root, Δ.IsPos a →
    (Center.dotAction H Δ g.val mu+ρ) ((rootSystem H).coroot a) = 0 →
    ∀ n : ℕ, 0 < n →
      (Center.dotAction H Δ g.val lam+ρ) ((rootSystem H).coroot a) ≠ (n : K)

/-- An integral positive source reflection acts inside the same actual integral group. -/
def reflectedLabel (g : G) (a : H.root) (ha : IntegralRoot H (Center.dotAction H Δ g.val lam+ρ) a) : G := by
  have hdiff : (Center.dotAction H Δ g.val lam+ρ)-(lam+ρ) ∈ rootLattice H := by
    simpa only [Center.dotAction,sub_add_cancel] using g.property.2
  have ha' := (Jantzen.Deformation.integralRoot_iff_of_sub_mem_rootLattice H ξ _ hdiff a).mp ha
  exact ⟨RootPairing.Equiv.reflection (rootSystem H) a,
    integralReflection_mem_rootCosetStabilizer H ξ a ha'⟩ * g

theorem reflectedLabel_dot (g : G) (a : H.root)
    (ha : IntegralRoot H (Center.dotAction H Δ g.val lam+ρ) a) (t : H →ₗ[K] K) :
    Center.dotAction H Δ (reflectedLabel H Δ lam g a ha).val t =
      Center.dotAction H Δ g.val t -
        (Center.dotAction H Δ g.val t+ρ) ((rootSystem H).coroot a) • (rootSystem H).root a := by
  change Center.dotAction H Δ (RootPairing.Equiv.reflection (rootSystem H) a * g.val) t = _
  rw [Center.dotAction_mul,Verma.rootDotWeight_eq]

/-- The relation lifting a positive reflection step specializes to a weak root-order step. -/
theorem specialize_step (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (P).Base) (hf : InFace H Δ lam mu C)
    (g : G) (a : H.root) (ha : Δ.IsPos a) (n : ℕ) (hn : 0 < n)
    (hs : (Center.dotAction H Δ g.val lam+ρ) ((rootSystem H).coroot a) = (n : K)) :
    let v := reflectedLabel H Δ lam g a ⟨(n : ℤ),by simpa using hs⟩
    rootOrder (Center.dotAction H Δ v.val mu) (Center.dotAction H Δ g.val mu) := by
  dsimp only
  obtain ⟨m,hm⟩ := specialize_positive_coroot H Δ lam mu h C hf g a n hn hs
  apply Verma.weightLE_of_sub_eq_nat_root H Δ a ha m
  rw [reflectedLabel_dot,hm,sub_sub_cancel]

/-- A full downward strong-linkage chain specializes to a weak downward chain in target weights. -/
theorem specialize_linkage (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (P).Base) (hf : InFace H Δ lam mu C)
    {s t : H →ₗ[K] K} (hst : Verma.StrongLinkage H Δ s t) :
    ∀ g : G, t = Center.dotAction H Δ g.val lam →
      ∃ v : G, s = Center.dotAction H Δ v.val lam ∧
        rootOrder (Center.dotAction H Δ v.val mu) (Center.dotAction H Δ g.val mu) := by
  induction hst with
  | refl =>
    intro g hg
    exact ⟨g,hg,weightLE_refl _ _⟩
  | @tail middle top _ hstep ih =>
    intro g hg
    obtain ⟨a,ha,n,hn,hs,hm⟩ := hstep
    rw [hg] at hs hm
    let u := reflectedLabel H Δ lam g a ⟨(n:ℤ),by simpa using hs⟩
    have hu : middle = Center.dotAction H Δ u.val lam := by
      rw [hm,reflectedLabel_dot,hs]
    obtain ⟨v,hv,hvu⟩ := ih u hu
    exact ⟨v,hv,weightLE_trans hvu (specialize_step H Δ lam mu h C hf g a ha n hn hs)⟩

/-- The geometric upper-wall condition implies the strong-linkage fiber criterion. -/
theorem maximal_of_upperWalls (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (P).Base) (hf : InFace H Δ lam mu C) (g : G)
    (hg : upperWalls H Δ lam mu g) :
    MaximalInFiber H Δ lam mu (label H Δ lam g) := by
  intro v hlink hev
  change Verma.StrongLinkage H Δ (Center.dotAction H Δ v.val lam) (Center.dotAction H Δ g.val lam) at hlink
  change Center.dotAction H Δ v.val mu = Center.dotAction H Δ g.val mu at hev
  obtain he | ⟨middle,hmid,hstep⟩ := Relation.ReflTransGen.cases_tail hlink
  · exact he.symm
  obtain ⟨a,ha,n,hn,hs,hm⟩ := hstep
  let u := reflectedLabel H Δ lam g a ⟨(n:ℤ),by simpa using hs⟩
  have hu : middle = Center.dotAction H Δ u.val lam := by rw [hm,reflectedLabel_dot,hs]
  obtain ⟨p,hp,hpu⟩ := specialize_linkage H Δ lam mu h C hf hmid u hu
  have ht := dot_eq_target_of_source H Δ lam mu C hf v (label H Δ lam p) hp
  change Center.dotAction H Δ v.val mu = Center.dotAction H Δ p.val mu at ht
  rw [← ht,hev] at hpu
  have hug := specialize_step H Δ lam mu h C hf g a ha n hn hs
  have heq := weightLE_antisymm Δ.linearIndepOn_root hug hpu
  change Center.dotAction H Δ u.val mu = Center.dotAction H Δ g.val mu at heq
  rw [reflectedLabel_dot] at heq
  have hzero := sub_eq_self.mp heq
  have hw := (smul_eq_zero.mp hzero).resolve_right ((rootSystem H).ne_zero a)
  exact False.elim (hg a ha hw n hn hs)

/-- A new lower wall supplies a distinct lower weight in the same target fiber. -/
theorem upperWalls_of_maximal (g : G) (hg : MaximalInFiber H Δ lam mu (label H Δ lam g)) :
    upperWalls H Δ lam mu g := by
  intro a ha hzero n hn hs
  let u := reflectedLabel H Δ lam g a ⟨(n:ℤ),by simpa using hs⟩
  have he : Center.dotAction H Δ u.val lam =
      Center.dotAction H Δ g.val lam - (n : K) • (rootSystem H).root a := by
    rw [reflectedLabel_dot,hs]
  have hf : Center.dotAction H Δ u.val mu = Center.dotAction H Δ g.val mu := by
    rw [reflectedLabel_dot,hzero,zero_smul,sub_zero]
  have hlink : Verma.StrongLinkage H Δ (Center.dotAction H Δ u.val lam)
      (Center.dotAction H Δ g.val lam) := .single ⟨a,ha,n,hn,hs,he⟩
  have hg' := hg (label H Δ lam u) hlink hf
  change Center.dotAction H Δ u.val lam = Center.dotAction H Δ g.val lam at hg'
  rw [he] at hg'
  exact (smul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)) ((rootSystem H).ne_zero a))
    (sub_eq_self.mp hg')

/-- Humphreys 7.9: an actual simple survives translation exactly in the upper closure
of the transported integral face, for arbitrary compatible source and target. -/
theorem nonzero_iff_upperWalls (B : (rationalPairing H).Base)
    (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (P).Base) (hf : InFace H Δ lam mu C) (g : G) :
    ¬ IsZero ((translation H Δ lam mu h).obj (orbitSimple H Δ lam (label H Δ lam g))) ↔
      upperWalls H Δ lam mu g :=
  (nonzero_iff H Δ B lam mu h C hf (label H Δ lam g)).trans
    ⟨upperWalls_of_maximal H Δ lam mu g, maximal_of_upperWalls H Δ lam mu h C hf g⟩

end BGG.TranslationRootCosetUpperClosure

