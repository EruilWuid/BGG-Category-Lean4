import BGG.CategoryO.TwoWeightClassification

/-! Indecomposability tests and obstructions to splitting in the five-object classification. -/
noncomputable section
namespace BGG.TwoWeight
variable {R X A B D S T : Type*} [Ring R]
    [AddCommGroup X] [Module R X] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]
    [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]
set_option maxHeartbeats 1400000

/-- Every nonzero quotient of a module with a largest proper submodule
again has a largest proper submodule. In the strict intermediate case
this submodule is nonzero. -/
theorem intermediate_quotient (M : Submodule R B) (ht : M ≠ ⊤)
    (hm : ∀ Z : Submodule R B, Z ≠ ⊤ → Z ≤ M)
    (p : B →ₗ[R] D) (hp : Function.Surjective p) (hk : p.ker < M) :
    ModuleIndecomposable R D ∧ ¬ IsSimpleModule R D := by
  have hmt : M.map p ≠ ⊤ := by
    intro he
    have he' := congrArg (Submodule.comap p) he
    rw [Submodule.comap_map_eq_self hk.le, Submodule.comap_top] at he'
    exact ht he'
  have hmb : M.map p ≠ ⊥ := by
    intro he
    apply hk.not_ge
    intro x hx
    have hx' : p x ∈ M.map p := Submodule.mem_map_of_mem hx
    rw [he] at hx'
    exact hx'
  have hproper (Z : Submodule R D) (hz : Z ≠ ⊤) : Z ≤ M.map p := by
    have hpz : Z.comap p ≠ ⊤ := fun he => hz (Submodule.comap_injective_of_surjective hp
      (he.trans (Submodule.comap_top _).symm))
    rw [← Submodule.map_comap_eq_of_surjective hp Z]
    exact Submodule.map_mono (hm _ hpz)
  constructor
  · have hD : Nontrivial D := by
      by_contra! hzero
      apply hmt
      apply top_unique
      intro x _
      rw [Subsingleton.elim x (0 : D)]
      exact Submodule.zero_mem _
    refine ⟨hD,?_⟩
    intro Y Z h
    by_cases hy : Y = ⊤
    · exact Or.inr (eq_bot_of_top_isCompl (hy ▸ h))
    by_cases hz : Z = ⊤
    · exact Or.inl (eq_bot_of_isCompl_top (hz ▸ h))
    exact (hmt (top_unique (h.sup_eq_top ▸ sup_le (hproper Y hy) (hproper Z hz)))).elim
  · intro hs
    exact (eq_bot_or_eq_top (M.map p)).elim hmb hmt

/-- A nonzero retract of an indecomposable module has a surjective inclusion
and an injective projection. -/
theorem rigid_retract [Nontrivial A] (hB : ModuleIndecomposable R B)
    (g : A →ₗ[R] B) (r : B →ₗ[R] A) (hr : ∀ x, r (g x) = x) :
    Function.Surjective g ∧ Function.Injective r := by
  let e := g.comp r
  have he : IsIdempotentElem e := by
    show e * e = e
    ext x
    exact congrArg g (hr (r x))
  have hone : e = 1 := by
    rcases hB.idempotent_eq_zero_or_one e he with hz|ho
    · obtain ⟨a,ha⟩ := exists_ne (0 : A)
      have hf : e (g a) = g a := congrArg g (hr a)
      rw [hz,LinearMap.zero_apply] at hf
      have hi : Function.Injective g := Function.LeftInverse.injective hr
      exact (ha (hi (hf.symm.trans (map_zero g).symm))).elim
    · exact ho
  have h : Function.LeftInverse g r := fun x => DFunLike.congr_fun hone x
  exact ⟨h.surjective,h.injective⟩

/-- An explicit nonzero proper submodule rules out simplicity. -/
theorem not_simple_with_proper (M : Submodule R X) (h₀ : M ≠ ⊥) (h₁ : M ≠ ⊤) :
    ¬ IsSimpleModule R X := by
  intro h
  exact (eq_bot_or_eq_top M).elim h₀ h₁

end BGG.TwoWeight
