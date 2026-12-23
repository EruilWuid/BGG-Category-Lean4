import BGG.CategoryO.LoewyRadicalSeries

/-! The increasing Loewy series of a finite-length module by successive socles. -/

noncomputable section

namespace BGG.LoewySocleSeries

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The socle is the sum of the simple submodules. -/
def socle (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Submodule R M :=
  ⨆ P ∈ {P : Submodule R M | IsSimpleModule R P}, P

/-- Every simple submodule is contained in the socle. -/
theorem simple_le_socle {Q : Submodule R M} (hQ : IsSimpleModule R Q) : Q ≤ socle R M :=
  le_biSup (fun P : Submodule R M => P) hQ

/-- The actual socle is semisimple. -/
theorem socle_semisimple : IsSemisimpleModule R (socle R M) := by
  apply isSemisimpleModule_biSup_of_isSemisimpleModule_submodule
  intro P hp
  letI : IsSimpleModule R P := hp
  infer_instance

/-- The next socle step is the preimage of the socle of the quotient. -/
def socleAbove (Q : Submodule R M) : Submodule R M :=
  (socle R (M ⧸ Q)).comap Q.mkQ

/-- Taking the socle of the quotient gives a larger submodule of the original module. -/
theorem le_socleAbove (Q : Submodule R M) : Q ≤ socleAbove Q := by
  intro x hx
  change Q.mkQ x ∈ socle R (M ⧸ Q)
  rw [show Q.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero Q).mpr hx]
  exact (socle R (M ⧸ Q)).zero_mem

/-- The next layer is the actual socle of the quotient. -/
def socleAbove_layerEquiv (Q : Submodule R M) :
    (socleAbove Q ⧸ Q.comap (socleAbove Q).subtype) ≃ₗ[R] socle R (M ⧸ Q) := by
  let f : socleAbove Q →ₗ[R] socle R (M ⧸ Q) :=
    (Q.mkQ.comp (socleAbove Q).subtype).codRestrict _ (fun x => x.property)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := Q.mkQ_surjective y.val
    have hy : x ∈ socleAbove Q := by
      change Q.mkQ x ∈ socle R (M ⧸ Q)
      rw [hx]
      exact y.property
    exact ⟨⟨x,hy⟩,Subtype.ext hx⟩
  have hk : Q.comap (socleAbove Q).subtype = f.ker := by
    ext x
    rw [Submodule.mem_comap,LinearMap.mem_ker]
    constructor
    · intro hx
      apply Subtype.ext
      exact (Submodule.Quotient.mk_eq_zero Q).mpr hx
    · intro hx
      exact (Submodule.Quotient.mk_eq_zero Q).mp (congrArg Subtype.val hx)
  exact (Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hs)

/-- A proper step strictly grows whenever the quotient has finite length and is nonzero. -/
theorem lt_socleAbove [IsArtinian R M] (Q : Submodule R M) (hQ : Q ≠ ⊤) :
    Q < socleAbove Q := by
  letI : Nontrivial (M ⧸ Q) := Submodule.Quotient.nontrivial_iff.mpr hQ
  obtain ⟨A,hA,_⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule R (M ⧸ Q))).resolve_left top_ne_bot
  letI : IsSimpleModule R A := isSimpleModule_iff_isAtom.mpr hA
  letI : Nontrivial A := IsSimpleModule.nontrivial R A
  obtain ⟨y,hy⟩ := exists_ne (0 : A)
  obtain ⟨x,hx⟩ := Q.mkQ_surjective y.val
  have hs : x ∈ socleAbove Q := by
    change Q.mkQ x ∈ socle R (M ⧸ Q)
    rw [hx]
    exact simple_le_socle (R := R) inferInstance y.property
  refine lt_of_le_of_ne (le_socleAbove Q) ?_
  intro he
  have hq : x ∈ Q := he.symm ▸ hs
  exact hy (Subtype.ext (hx.symm.trans ((Submodule.Quotient.mk_eq_zero Q).mpr hq)))

/-- The Loewy socle series starts at zero and repeatedly takes the socle of the quotient. -/
def series (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : ℕ → Submodule R M
  | 0 => ⊥
  | n+1 => socleAbove (series R M n)

theorem monotone : Monotone (series R M) :=
  monotone_nat_of_le_succ (fun n => le_socleAbove (series R M n))

/-- Every successive quotient of the socle series is semisimple. -/
theorem layer_semisimple (n : ℕ) :
    IsSemisimpleModule R ((series R M (n+1)) ⧸ ((series R M n).comap (series R M (n+1)).subtype)) :=
  (socleAbove_layerEquiv (series R M n)).isSemisimpleModule_iff.mpr socle_semisimple

/-- The increasing socle series exhausts every finite-length module. -/
theorem eventually_top (h : IsFiniteLength R M) :
    ∃ n, ∀ m ≥ n, series R M m = ⊤ := by
  obtain ⟨hN,hA⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp h
  letI := hN
  letI := hA
  let f : ℕ →o Submodule R M := ⟨series R M,monotone⟩
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr hN f
  have hs : series R M n = series R M (n+1) := hn (n+1) (Nat.le_succ _)
  have ht : series R M n = ⊤ := by
    by_contra hne
    exact (lt_socleAbove (series R M n) hne).ne hs
  exact ⟨n,fun m hm => (hn m hm).symm.trans ht⟩

end BGG.LoewySocleSeries
