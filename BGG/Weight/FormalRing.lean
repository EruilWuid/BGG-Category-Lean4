import BGG.Weight.Order
import Mathlib.Data.Finsupp.Interval
import Mathlib.Algebra.BigOperators.Finprod

/-! Integer-valued formal characters with support in finitely many downward root cones. -/
noncomputable section
namespace BGG
open scoped Classical
variable {K V I : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- The support may be infinite, but has finitely many upper bounds in the root order. -/
def BoundedSupport (α : I → V) (f : V → ℤ) : Prop :=
  ∃ s : Finset V, ∀ ν, f ν ≠ 0 → ∃ μ ∈ s, WeightLE (k := K) α ν μ

/-- Fixed summation weight and two cone bounds leave only finitely many decompositions. -/
theorem finite_cone_convolution {α : I → V} (hα : LinearIndependent K α) (a b χ : V) :
    {ν : V | WeightLE (k := K) α ν a ∧ WeightLE (k := K) α (χ - ν) b}.Finite := by
  classical
  let S := {ν : V | WeightLE (k := K) α ν a ∧ WeightLE (k := K) α (χ - ν) b}
  by_cases hs : S.Nonempty
  · obtain ⟨ν₀, ⟨c₀,hc₀⟩, ⟨d₀,hd₀⟩⟩ := hs
    let C := c₀+d₀
    have hC : positiveCombination (k := K) α C = a+b-χ := by
      rw [map_add, ←hc₀, ←hd₀]
      abel
    have hsub : S ⊆ (fun c : I →₀ ℕ => a-positiveCombination (k := K) α c) '' Set.Icc 0 C := by
      rintro ν ⟨⟨c,hc⟩,⟨d,hd⟩⟩
      have hcd : c+d=C := by
        apply positiveCombination_injective hα
        rw [map_add, hC, ←hc, ←hd]
        abel
      refine ⟨c, ⟨bot_le, ?_⟩, ?_⟩
      · rw [←hcd]
        exact le_add_of_nonneg_right bot_le
      · dsimp only
        rw [←hc]
        abel
    exact ((Set.finite_Icc 0 C).image _).subset hsub
  · change S.Finite
    rw [Set.not_nonempty_iff_eq_empty.mp hs]
    exact Set.finite_empty

namespace BoundedSupport
variable {α : I → V} {f g : V → ℤ}

theorem zero : BoundedSupport (K := K) α 0 := by
  exact ⟨∅, fun ν h => (h rfl).elim⟩

theorem add (hf : BoundedSupport (K := K) α f) (hg : BoundedSupport (K := K) α g) :
    BoundedSupport (K := K) α (f+g) := by
  classical
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  refine ⟨s∪t, ?_⟩
  intro ν h
  by_cases hfn : f ν = 0
  · have hgn : g ν ≠ 0 := by simpa only [Pi.add_apply, hfn, zero_add] using h
    obtain ⟨μ,hμ,hle⟩ := ht ν hgn
    exact ⟨μ, Finset.mem_union_right _ hμ, hle⟩
  · obtain ⟨μ,hμ,hle⟩ := hs ν hfn
    exact ⟨μ, Finset.mem_union_left _ hμ, hle⟩

theorem neg (hf : BoundedSupport (K := K) α f) : BoundedSupport (K := K) α (-f) := by
  obtain ⟨s,hs⟩ := hf
  exact ⟨s, fun ν h => hs ν (by simpa only [Pi.neg_apply, neg_ne_zero] using h)⟩

theorem convolution_finite (hα : LinearIndependent K α)
    (hf : BoundedSupport (K := K) α f) (hg : BoundedSupport (K := K) α g) (χ : V) :
    (Function.support (fun ν => f ν * g (χ-ν))).Finite := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  apply ((s.finite_toSet.biUnion fun a ha => t.finite_toSet.biUnion
    fun b hb => finite_cone_convolution hα a b χ)).subset
  intro ν hν
  obtain ⟨a,ha,hlea⟩ := hs ν (left_ne_zero_of_mul hν)
  obtain ⟨b,hb,hleb⟩ := ht (χ-ν) (right_ne_zero_of_mul hν)
  exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha,
    Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb, hlea, hleb⟩⟩⟩⟩
end BoundedSupport

/-- The additive group underlying the formal character ring. -/
def boundedCharacterSubgroup (α : I → V) : AddSubgroup (V → ℤ) where
  carrier := BoundedSupport (K := K) α
  zero_mem' := BoundedSupport.zero
  add_mem' := BoundedSupport.add
  neg_mem' := BoundedSupport.neg

abbrev FormalCharacter (α : I → V) := ↥(boundedCharacterSubgroup (K := K) α)

/-- Convolution, whose coefficient sums have finite support for bounded characters. -/
def convolution (f g : V → ℤ) (χ : V) : ℤ := ∑ᶠ ν, f ν * g (χ-ν)

/-- The formal exponential at a single weight. -/
def weightDelta (μ : V) : V → ℤ := fun χ => if χ=μ then 1 else 0

@[simp] theorem weightDelta_self (μ : V) : weightDelta μ μ = 1 := by simp [weightDelta]

theorem boundedSupport_weightDelta (α : I → V) (μ : V) :
    BoundedSupport (K := K) α (weightDelta μ) := by
  classical
  refine ⟨{μ}, ?_⟩
  intro ν hν
  have he : ν=μ := by by_contra hn; exact hν (by simp [weightDelta, hn])
  subst ν
  exact ⟨μ, Finset.mem_singleton_self μ, weightLE_refl α μ⟩

theorem convolution_comm (f g : V → ℤ) : convolution f g = convolution g f := by
  funext χ
  unfold convolution
  rw [← finsum_comp_equiv (Equiv.subLeft χ)]
  apply finsum_congr
  intro ν
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  exact mul_comm _ _

@[simp] theorem weightDelta_convolution (μ χ : V) (f : V → ℤ) :
    convolution (weightDelta μ) f χ = f (χ-μ) := by
  unfold convolution
  rw [finsum_eq_single _ μ]
  · simp [weightDelta]
  · intro ν hν
    simp [weightDelta, hν]

@[simp] theorem convolution_weightDelta (μ χ : V) (f : V → ℤ) :
    convolution f (weightDelta μ) χ = f (χ-μ) := by
  rw [convolution_comm, weightDelta_convolution]

theorem weightDelta_convolution_weightDelta (μ ν : V) :
    convolution (weightDelta μ) (weightDelta ν) = weightDelta (μ+ν) := by
  funext χ
  rw [convolution_weightDelta]
  simp only [weightDelta, sub_eq_iff_eq_add, add_comm μ ν]

/-- Convolution preserves the finite union of downward cones condition. -/
theorem BoundedSupport.convolution {α : I → V} {f g : V → ℤ}
    (hf : BoundedSupport (K := K) α f) (hg : BoundedSupport (K := K) α g) :
    BoundedSupport (K := K) α (convolution f g) := by
  classical
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  refine ⟨(s ×ˢ t).image (fun p => p.1+p.2), ?_⟩
  intro χ hχ
  have hex : ∃ ν, f ν * g (χ-ν) ≠ 0 := by
    by_contra! hn
    exact hχ (by simp only [BGG.convolution, hn, finsum_zero])
  obtain ⟨ν,hν⟩ := hex
  obtain ⟨a,ha,c,hc⟩ := hs ν (left_ne_zero_of_mul hν)
  obtain ⟨b,hb,d,hd⟩ := ht (χ-ν) (right_ne_zero_of_mul hν)
  refine ⟨a+b, Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩,
    c+d, ?_⟩
  rw [map_add, ←hc, ←hd]
  abel

/-- Three cone bounds give a finite set of three-term decompositions. -/
theorem finite_cone_convolution_triple {α : I → V} (hα : LinearIndependent K α)
    (a b c χ : V) :
    {p : V × V | WeightLE (k := K) α p.1 a ∧ WeightLE (k := K) α p.2 b ∧
      WeightLE (k := K) α (χ-p.1-p.2) c}.Finite := by
  have hs := finite_cone_convolution hα a (b+c) χ
  apply (hs.biUnion (fun ν hν => (finite_cone_convolution hα b c (χ-ν)).image
    (fun η => (ν,η)))).subset
  rintro ⟨ν,η⟩ ⟨hν,hη,hw⟩
  have hsum : WeightLE (k := K) α (χ-ν) (b+c) := by
    obtain ⟨d,hd⟩ := hη
    obtain ⟨e,he⟩ := hw
    refine ⟨d+e, ?_⟩
    rw [map_add, ←hd, ←he]
    abel
  exact Set.mem_iUnion.mpr ⟨ν, Set.mem_iUnion.mpr ⟨⟨hν,hsum⟩,η,⟨hη,hw⟩,rfl⟩⟩

theorem BoundedSupport.triple_finite {α : I → V} (hα : LinearIndependent K α)
    {f g h : V → ℤ} (hf : BoundedSupport (K := K) α f)
    (hg : BoundedSupport (K := K) α g) (hh : BoundedSupport (K := K) α h) (χ : V) :
    (Function.support (fun p : V × V => f p.1 * g p.2 * h (χ-p.1-p.2))).Finite := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  obtain ⟨u,hu⟩ := hh
  apply (s.finite_toSet.biUnion (fun a ha => t.finite_toSet.biUnion
    (fun b hb => u.finite_toSet.biUnion (fun c hc =>
      finite_cone_convolution_triple hα a b c χ)))).subset
  intro p hp
  have hab := left_ne_zero_of_mul hp
  obtain ⟨a,ha,hlea⟩ := hs p.1 (left_ne_zero_of_mul hab)
  obtain ⟨b,hb,hleb⟩ := ht p.2 (right_ne_zero_of_mul hab)
  obtain ⟨c,hc,hlec⟩ := hu _ (right_ne_zero_of_mul hp)
  exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha, Set.mem_iUnion.mpr
    ⟨b, Set.mem_iUnion.mpr ⟨hb, Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr
    ⟨hc,hlea,hleb,hlec⟩⟩⟩⟩⟩⟩

/-- Finite joint support justifies exchanging two otherwise unbounded sums. -/
theorem finsum_comm_of_finite_joint_support {A B : Type*} (f : A → B → ℤ)
    (hf : (Function.support (Function.uncurry f)).Finite) :
    (∑ᶠ a, ∑ᶠ b, f a b) = ∑ᶠ b, ∑ᶠ a, f a b := by
  classical
  let s := hf.toFinset.image Prod.fst
  let t := hf.toFinset.image Prod.snd
  have ha (a b) (h : f a b ≠ 0) : a ∈ s :=
    Finset.mem_image.mpr ⟨(a,b), hf.mem_toFinset.mpr h, rfl⟩
  have hb (a b) (h : f a b ≠ 0) : b ∈ t :=
    Finset.mem_image.mpr ⟨(a,b), hf.mem_toFinset.mpr h, rfl⟩
  have hrow (a) : (∑ᶠ b, f a b) = ∑ b ∈ t, f a b :=
    finsum_eq_finsetSum_of_support_subset _ (fun b h => hb a b h)
  have hcol (b) : (∑ᶠ a, f a b) = ∑ a ∈ s, f a b :=
    finsum_eq_finsetSum_of_support_subset _ (fun a h => ha a b h)
  simp_rw [hrow, hcol]
  rw [finsum_eq_finsetSum_of_support_subset _ (s := s) ?_,
    finsum_eq_finsetSum_of_support_subset _ (s := t) ?_]
  · exact Finset.sum_comm
  · intro b hb'
    by_contra hbn
    apply hb'
    exact Finset.sum_eq_zero (fun a ha' => by by_contra hn; exact hbn (hb a b hn))
  · intro a ha'
    by_contra han
    apply ha'
    exact Finset.sum_eq_zero (fun b hb' => by by_contra hn; exact han (ha a b hn))

/-- Associativity follows from the proved finite set of three-term decompositions. -/
theorem convolution_assoc {α : I → V} (hα : LinearIndependent K α)
    {f g h : V → ℤ} (hf : BoundedSupport (K := K) α f)
    (hg : BoundedSupport (K := K) α g) (hh : BoundedSupport (K := K) α h) :
    convolution (convolution f g) h = convolution f (convolution g h) := by
  funext χ
  have hjoint : (Function.support (Function.uncurry
      (fun ν η => f η * g (ν-η) * h (χ-ν)))).Finite := by
    apply ((hf.triple_finite hα hg hh χ).image (fun p : V × V => (p.1+p.2,p.1))).subset
    rintro ⟨ν,η⟩ hp
    refine ⟨(η,ν-η), ?_, ?_⟩
    · change f η * g (ν-η) * h (χ-η-(ν-η)) ≠ 0
      have he : χ-η-(ν-η) = χ-ν := by abel
      rw [he]
      exact hp
    · simp
  unfold convolution
  simp_rw [finsum_mul]
  rw [finsum_comm_of_finite_joint_support _ hjoint]
  apply finsum_congr
  intro η
  rw [mul_finsum]
  rw [←finsum_comp_equiv (Equiv.addLeft η)]
  apply finsum_congr
  intro ν
  change f η * g (η+ν-η) * h (χ-(η+ν)) = f η * (g ν * h (χ-η-ν))
  rw [add_sub_cancel_left]
  have he : χ-(η+ν) = χ-η-ν := by abel
  rw [he, mul_assoc]

theorem convolution_add {α : I → V} (hα : LinearIndependent K α)
    {f g h : V → ℤ} (hf : BoundedSupport (K := K) α f)
    (hg : BoundedSupport (K := K) α g) (hh : BoundedSupport (K := K) α h) :
    convolution f (g+h) = convolution f g + convolution f h := by
  funext χ
  simp only [convolution, Pi.add_apply, mul_add]
  exact finsum_add_distrib (hf.convolution_finite hα hg χ) (hf.convolution_finite hα hh χ)

theorem add_convolution {α : I → V} (hα : LinearIndependent K α)
    {f g h : V → ℤ} (hf : BoundedSupport (K := K) α f)
    (hg : BoundedSupport (K := K) α g) (hh : BoundedSupport (K := K) α h) :
    convolution (f+g) h = convolution f h + convolution g h := by
  rw [convolution_comm (f+g) h, convolution_add hα hh hf hg,
    convolution_comm h f, convolution_comm h g]

namespace FormalCharacter
variable {α : I → V}

/-- Multiplication is convolution, not pointwise multiplication. -/
instance : Mul (FormalCharacter (K := K) α) :=
  ⟨fun f g => ⟨convolution f.val g.val, f.property.convolution g.property⟩⟩

/-- The identity is the delta function at zero. -/
instance : One (FormalCharacter (K := K) α) :=
  ⟨⟨weightDelta 0, boundedSupport_weightDelta α 0⟩⟩

/-- Explicit because the same weight space may have different choices of positive roots. -/
@[instance_reducible] def commRing (hα : LinearIndependent K α) : CommRing (FormalCharacter (K := K) α) where
  __ := (inferInstance : AddCommGroup (FormalCharacter (K := K) α))
  __ := (inferInstance : Mul (FormalCharacter (K := K) α))
  __ := (inferInstance : One (FormalCharacter (K := K) α))
  mul_assoc f g h := Subtype.ext (convolution_assoc hα f.property g.property h.property)
  one_mul f := Subtype.ext (by funext χ; exact (weightDelta_convolution 0 χ f.val).trans (by simp))
  mul_one f := Subtype.ext (by funext χ; exact (convolution_weightDelta 0 χ f.val).trans (by simp))
  left_distrib f g h := Subtype.ext (convolution_add hα f.property g.property h.property)
  right_distrib f g h := Subtype.ext (add_convolution hα f.property g.property h.property)
  zero_mul f := Subtype.ext (by funext χ; change convolution 0 f.val χ = 0; simp [convolution])
  mul_zero f := Subtype.ext (by funext χ; change convolution f.val 0 χ = 0; simp [convolution])
  mul_comm f g := Subtype.ext (convolution_comm f.val g.val)

/-- The formal exponential e(μ) as an element of the character ring. -/
def exponential (μ : V) : FormalCharacter (K := K) α :=
  ⟨weightDelta μ, boundedSupport_weightDelta α μ⟩

theorem exponential_mul (μ ν : V) :
    exponential (K := K) (α := α) μ * exponential ν = exponential (μ+ν) :=
  Subtype.ext (weightDelta_convolution_weightDelta μ ν)

@[simp] theorem mul_val (f g : FormalCharacter (K := K) α) :
    (f*g).val = convolution f.val g.val := rfl

@[simp] theorem one_val : (1 : FormalCharacter (K := K) α).val = weightDelta 0 := rfl

@[simp] theorem exponential_val (μ : V) :
    (exponential (K := K) (α := α) μ).val = weightDelta μ := rfl

@[simp] theorem mul_exponential_apply (f : FormalCharacter (K := K) α) (μ χ : V) :
    (f * exponential μ).val χ = f.val (χ-μ) := convolution_weightDelta μ χ f.val

@[simp] theorem exponential_mul_apply (f : FormalCharacter (K := K) α) (μ χ : V) :
    (exponential μ * f).val χ = f.val (χ-μ) := weightDelta_convolution μ χ f.val

end FormalCharacter
end BGG









