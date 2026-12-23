import BGG.Weight.Order

set_option maxHeartbeats 4000000
noncomputable section
namespace BGG

/-- For finitely many linear maps lowering a regular cone direction, every
vector becomes maximal for the integral cone order after a sufficiently large
natural shift. No order or integrality on the ground field or vector is needed. -/
theorem exists_maximal_nsmul_shift
    {K V I G : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [Fintype I] [Fintype G] (α : I → V) (hα : LinearIndependent K α)
    (T : G → V →ₗ[K] V) (ρ : V)
    (hρ : ∀ g, WeightLE (k:=K) α (T g ρ) ρ)
    (hfix : ∀ g, T g ρ = ρ → ∀ v, T g v = v) (ξ : V) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ g,
      WeightLE (k:=K) α (ξ + n • ρ) (T g (ξ + n • ρ)) →
        ξ + n • ρ = T g (ξ + n • ρ) := by
  classical
  let B : G → I →₀ ℕ := fun g =>
    if h : WeightLE (k:=K) α ξ (T g ξ) then h.choose else 0
  have hB (g : G) (h : WeightLE (k:=K) α ξ (T g ξ)) :
      T g ξ - ξ = positiveCombination (k:=K) α (B g) := by
    dsimp [B]
    rw [dif_pos h]
    exact h.choose_spec
  let bound : ℕ := ∑ g : G, ∑ i : I, B g i
  refine ⟨bound + 1, ?_⟩
  intro n hn g hupper
  obtain ⟨d, hd⟩ := hρ g
  obtain ⟨c, hc⟩ := hupper
  have hrep : T g ξ - ξ = positiveCombination (k:=K) α (c + n • d) := by
    calc
      T g ξ - ξ = (T g (ξ + n • ρ) - (ξ + n • ρ)) + n • (ρ - T g ρ) := by
        simp only [map_add, map_nsmul, smul_sub]
        abel
      _ = positiveCombination (k:=K) α c + n • positiveCombination (k:=K) α d := by rw [hc, hd]
      _ = positiveCombination (k:=K) α (c + n • d) := by rw [map_add, map_nsmul]
  have he : B g = c + n • d :=
    positiveCombination_injective hα ((hB g ⟨c+n•d,hrep⟩).symm.trans hrep)
  have hd0 : d = 0 := by
    ext i
    have hi := congrArg (fun b : I →₀ ℕ => b i) he
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hi
    have hb : B g i ≤ bound :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (show (∑ i : I, B g i) ≤ ∑ g : G, ∑ i : I, B g i from
          Finset.single_le_sum (f := fun g : G => ∑ i : I, B g i)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ g))
    change d i = 0
    by_contra hz
    have hp : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr hz
    have hmul : n ≤ n * d i := by nlinarith
    omega
  have hg : T g ρ = ρ := by
    rw [hd0, map_zero, sub_eq_zero] at hd
    exact hd.symm
  simp only [map_add, map_nsmul, hg, hfix g hg ξ]
end BGG


