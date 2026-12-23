import BGG.Weight.OrderedWeightBasis

/-! Refining the order of a homogeneous basis at a prescribed extremal weight. -/
set_option Elab.async false
noncomputable section
namespace BGG.DirectVermaFlag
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
variable {E : Type*} [AddCommGroup E] [Module K E]
    [Module (UniversalEnvelopingAlgebra K L) E]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]
local notation "Idx" => Fin (finrank K E)
local notation "ι" => UniversalEnvelopingAlgebra.ι K
local notation "LeWt" => WeightLE (k := K) (fun i : Δ.support => RootPairing.root (rootSystem H) i)

variable (b : Ordered H Δ E)

theorem Ordered.wt_mem (i : Idx) : formalCharacter H E (b.wt i) ≠ 0 := by
  rw [← b.count H Δ]
  let : Nonempty {j : Idx // b.wt j = b.wt i} := ⟨⟨i,rfl⟩⟩
  exact_mod_cast (Nat.card_pos (α := {j : Idx // b.wt j = b.wt i})).ne'

theorem Ordered.index (μ : Wt) (hm : formalCharacter H E μ ≠ 0) : ∃ i, b.wt i = μ := by
  rw [← b.count H Δ] at hm
  by_contra! h
  let : IsEmpty {i : Idx // b.wt i = μ} := ⟨fun i => h i.val i.property⟩
  simp at hm

theorem Ordered.resort {J : Type*} [LinearOrder J] (key : Wt → J)
    (hk : ∀ i j, LeWt (b.wt i) (b.wt j) → b.wt i ≠ b.wt j → key (b.wt i) < key (b.wt j)) :
    ∃ d : Ordered H Δ E, Antitone (fun i => key (d.wt i)) := by
  let := weightOrder (fun i : Δ.support => (rootSystem H).root i) Δ.linearIndepOn_root
  obtain ⟨σ,hσ,he⟩ := order_indices b.wt key (fun i j h => hk i j h.le h.ne)
  refine ⟨⟨b.vec.reindex σ.symm,fun i => b.wt (σ i),?_,?_⟩,hσ⟩
  · intro i h
    rw [Basis.reindex_apply,Equiv.symm_symm]
    exact b.eigen _ _
  · exact fun i j hle hne => he i j (lt_of_le_of_ne hle hne)

variable [Module.Finite K E] [IsAlgClosed K]

theorem first_of_maximal (μ : Wt) (hm : formalCharacter H E μ ≠ 0)
    (hmax : ∀ η, formalCharacter H E η ≠ 0 → LeWt μ η → μ = η) :
    ∃ (d : Ordered H Δ E) (i : Idx), i.val = 0 ∧ d.wt i = μ := by
  obtain ⟨b⟩ := exists_ordered (E := E) H Δ
  let := weightOrder (fun i : Δ.support => (rootSystem H).root i) Δ.linearIndepOn_root
  have hs : StrictMono (toLinearExtension : Wt →o LinearExtension (Wt)) :=
    toLinearExtension.monotone.strictMono_of_injective (fun _ _ h => h)
  let key : Wt → WithTop (LinearExtension (Wt)) :=
    fun η => if η = μ then ⊤ else ↑(toLinearExtension η)
  have hk (i j : Idx) (hl : LeWt (b.wt i) (b.wt j)) (hn : b.wt i ≠ b.wt j) :
      key (b.wt i) < key (b.wt j) := by
    have hi : b.wt i ≠ μ := fun he => hn (he.trans (hmax _ (b.wt_mem H Δ j) (he ▸ hl)))
    by_cases hj : b.wt j = μ
    · simp [key,hi,hj]
    · simpa only [key,ite_eq_right hi,ite_eq_right hj,WithTop.coe_lt_coe] using hs (lt_of_le_of_ne hl hn)
  obtain ⟨d,hd⟩ := b.resort H Δ key hk
  obtain ⟨j,hj⟩ := d.index H Δ μ hm
  let i : Idx := ⟨0,by have := j.isLt; omega⟩
  refine ⟨d,i,rfl,?_⟩
  have h := hd (show i ≤ j from Nat.zero_le j.val)
  change key (d.wt j) ≤ key (d.wt i) at h
  by_contra hn
  simp [key,hj,hn] at h

theorem last_of_minimal (μ : Wt) (hm : formalCharacter H E μ ≠ 0)
    (hmin : ∀ η, formalCharacter H E η ≠ 0 → LeWt η μ → η = μ) :
    ∃ (d : Ordered H Δ E) (i : Idx), i.val+1 = finrank K E ∧ d.wt i = μ := by
  obtain ⟨b⟩ := exists_ordered (E := E) H Δ
  let := weightOrder (fun i : Δ.support => (rootSystem H).root i) Δ.linearIndepOn_root
  have hs : StrictMono (toLinearExtension : Wt →o LinearExtension (Wt)) :=
    toLinearExtension.monotone.strictMono_of_injective (fun _ _ h => h)
  let key : Wt → WithBot (LinearExtension (Wt)) :=
    fun η => if η = μ then ⊥ else ↑(toLinearExtension η)
  have hk (i j : Idx) (hl : LeWt (b.wt i) (b.wt j)) (hn : b.wt i ≠ b.wt j) :
      key (b.wt i) < key (b.wt j) := by
    have hj : b.wt j ≠ μ := fun he => hn ((hmin _ (b.wt_mem H Δ i) (he ▸ hl)).trans he.symm)
    by_cases hi : b.wt i = μ
    · simp [key,hi,hj]
    · simpa only [key,ite_eq_right hi,ite_eq_right hj,WithBot.coe_lt_coe] using hs (lt_of_le_of_ne hl hn)
  obtain ⟨d,hd⟩ := b.resort H Δ key hk
  obtain ⟨j,hj⟩ := d.index H Δ μ hm
  have hj' := j.isLt
  let i : Idx := ⟨finrank K E - 1,by omega⟩
  refine ⟨d,i,by dsimp [i]; omega,?_⟩
  have h := hd (show j ≤ i by change j.val ≤ finrank K E - 1; omega)
  change key (d.wt i) ≤ key (d.wt j) at h
  by_contra hn
  simp [key,hj,hn] at h

end BGG.DirectVermaFlag
