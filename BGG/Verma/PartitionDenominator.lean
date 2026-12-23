import BGG.Verma.PartitionDegree
import BGG.Verma.CharacterTranslation
import BGG.Verma.RootPartitionIndex

noncomputable section
namespace BGG.Verma.PartitionDenominator
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical BigOperators
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "I" => Fin (finrank K (nNeg H Δ))
local instance ringInstance : CommRing (FormalCharacter (K := K) (fun i : Δ.support => (rootSystem H).root i)) := characterRing H Δ

abbrev Fiber (S : Finset I) (ν : H →ₗ[K] K) :=
  {a : WeightExponents H Δ ν // ∀ j ∉ S, a.val j = 0}

def count (S : Finset I) (ν : H →ₗ[K] K) : ℕ := Fintype.card (Fiber H Δ S ν)

theorem full_count (ν : H →ₗ[K] K) : count H Δ Finset.univ ν = negativePartition H Δ ν := by
  rw [negativePartition_eq_card_exponents]
  exact Fintype.card_congr
    ⟨Subtype.val,fun a => ⟨a,by simp⟩,fun _ => rfl,fun _ => rfl⟩

theorem split_count (S : Finset I) (i : I) (hi : i ∉ S) (ν : H →ₗ[K] K) :
    count H Δ (insert i S) ν =
      count H Δ S ν + count H Δ (insert i S) (ν-negativeRootWeight H Δ i) := by
  let B := Fiber H Δ (insert i S) ν
  let p (b : B) := b.val.val i = 0
  let e₀ : Fiber H Δ S ν ≃ {b : B // p b} :=
    { toFun a := ⟨⟨a.val,fun j hj => a.property j (fun h => hj (Finset.mem_insert_of_mem h))⟩,a.property i hi⟩
      invFun b := ⟨b.val.val,by
        intro j hj
        by_cases hh : j = i
        · subst j; exact b.property
        · exact b.val.property j (by simp [hh,hj])⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let shift := ν-negativeRootWeight H Δ i
  let ins (a : Fiber H Δ (insert i S) shift) : {b : B // ¬p b} := by
    let v : WeightExponents H Δ (ν-1 • negativeRootWeight H Δ i) := ⟨a.val.val,by simpa [shift] using a.val.property⟩
    let b := insertRootExponent H Δ ν i 1 v
    refine ⟨⟨b.val,?_⟩,?_⟩
    · intro j hj
      have hn : j ≠ i := by rintro rfl; exact hj (Finset.mem_insert_self _ _)
      change ((Finsupp.single i (1 : ℕ) + a.val.val : I →₀ ℕ) j) = 0
      simp [Finsupp.single_apply,hn.symm,a.property j hj]
    · exact Nat.ne_of_gt b.property
  have hin : Function.Injective ins := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact add_left_cancel (congrArg (fun z : {x : B // ¬p x} => z.val.val.val) h)
  have hout : Function.Surjective ins := by
    intro b
    let y : {z : WeightExponents H Δ ν // 1 ≤ z.val i} := ⟨b.val.val,Nat.one_le_iff_ne_zero.mpr b.property⟩
    obtain ⟨a,ha⟩ := insertRootExponent_surjective H Δ ν i 1 y
    have hval := congrArg (fun z : {z : WeightExponents H Δ ν // 1 ≤ z.val i} => z.val.val) ha
    change Finsupp.single i 1 + a.val = b.val.val.val at hval
    have hs : ∀ j ∉ insert i S, a.val j = 0 := by
      intro j hj
      have hn : j ≠ i := by rintro rfl; exact hj (Finset.mem_insert_self _ _)
      simpa [Finsupp.single_apply,hn.symm,b.val.property j hj] using DFunLike.congr_fun hval j
    refine ⟨⟨⟨a.val,by simpa [shift] using a.property⟩,hs⟩,?_⟩
    exact Subtype.ext (Subtype.ext (Subtype.ext hval))
  let e := (Equiv.sumCongr e₀ (Equiv.ofBijective ins ⟨hin,hout⟩)).trans (Equiv.sumCompl p)
  simpa only [count,Fintype.card_sum] using (Fintype.card_congr e).symm

def restricted (S : Finset I) : (FormalCharacter (K := K) (fun i : Δ.support => (rootSystem H).root i)) := by
  refine ⟨fun ν => (count H Δ S ν : ℤ),?_⟩
  obtain ⟨T,hT⟩ := partitionCharacter_boundedSupport H Δ
  refine ⟨T,fun ν hν => hT ν ?_⟩
  intro hz
  have hfull : negativePartition H Δ ν = 0 := by change (negativePartition H Δ ν : ℤ) = 0 at hz; exact_mod_cast hz
  have hle := Fintype.card_le_of_injective (Subtype.val : Fiber H Δ S ν → WeightExponents H Δ ν) Subtype.val_injective
  have hcard : Fintype.card (Fiber H Δ S ν) ≤ negativePartition H Δ ν := hle.trans_eq (negativePartition_eq_card_exponents H Δ ν).symm
  apply hν
  change (Fintype.card (Fiber H Δ S ν) : ℤ) = 0
  exact_mod_cast Nat.eq_zero_of_le_zero (hfull ▸ hcard)

theorem cancel_factor (S : Finset I) (i : I) (hi : i ∉ S) :
    restricted H Δ (insert i S) * (1-FormalCharacter.exponential (negativeRootWeight H Δ i)) =
      restricted H Δ S := by
  rw [mul_sub,mul_one]
  apply Subtype.ext
  funext ν
  change (count H Δ (insert i S) ν : ℤ) -
    (restricted H Δ (insert i S) * FormalCharacter.exponential (negativeRootWeight H Δ i)).val ν = _
  rw [FormalCharacter.mul_exponential_apply]
  change (count H Δ (insert i S) ν : ℤ) - count H Δ (insert i S) (ν-negativeRootWeight H Δ i) =
    count H Δ S ν
  rw [split_count H Δ S i hi ν,Nat.cast_add,add_sub_cancel_right]

theorem empty_eq_one : restricted H Δ ∅ = 1 := by
  apply Subtype.ext
  funext ν
  change (Fintype.card (Fiber H Δ ∅ ν) : ℤ) = if ν=0 then 1 else 0
  have hz (a : Fiber H Δ ∅ ν) : a.val.val = 0 := Finsupp.ext (fun j => a.property j (by simp))
  by_cases h : ν=0
  · subst ν
    letI : Unique (Fiber H Δ ∅ 0) :=
      { default := ⟨⟨0,map_zero _⟩,by simp⟩
        uniq := fun a => Subtype.ext (Subtype.ext (hz a)) }
    simp
  · letI : IsEmpty (Fiber H Δ ∅ ν) := ⟨fun a => h (by simpa [hz a] using a.val.property.symm)⟩
    simp [h]

theorem product_cancel (S : Finset I) :
    restricted H Δ S * ∏ i ∈ S, (1-FormalCharacter.exponential (negativeRootWeight H Δ i)) = 1 := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, mul_one, empty_eq_one H Δ]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,← mul_assoc,cancel_factor H Δ S i hi,ih]

def denominator : (FormalCharacter (K := K) (fun i : Δ.support => (rootSystem H).root i)) :=
  ∏ a : {a : H.root // Δ.IsPos a}, (1-FormalCharacter.exponential (-(rootSystem H).root a.val))

theorem partition_mul_denominator : partitionElement H Δ * denominator H Δ = 1 := by
  have hf : restricted H Δ Finset.univ = partitionElement H Δ := by
    apply Subtype.ext
    funext ν
    exact congrArg (fun n : ℕ => (n : ℤ)) (full_count H Δ ν)
  have hp : (∏ i : I, (1-FormalCharacter.exponential (negativeRootWeight H Δ i) : (FormalCharacter (K := K) (fun i : Δ.support => (rootSystem H).root i)))) = denominator H Δ := by
    apply Fintype.prod_equiv (negativeBasisPositiveEquiv H Δ)
    intro i
    rw [negativeRootWeight_positive_index]
  simpa only [hf,hp] using product_cancel H Δ Finset.univ

end BGG.Verma.PartitionDenominator
