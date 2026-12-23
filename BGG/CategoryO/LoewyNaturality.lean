import BGG.CategoryO.LoewyRadicalSeries

/-! Naturality of the radical and minimality of the radical series. -/

noncomputable section

namespace BGG.LoewyRadicalSeries

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- A map into an Artinian module carries the source radical into the target radical. -/
theorem jacobson_map_le (f : M →ₗ[R] N) [IsArtinian R N] :
    (Module.jacobson R M).map f ≤ Module.jacobson R N := by
  let Q := Module.jacobson R N
  letI : IsSemisimpleModule R (N ⧸ Q) := head_semisimple
  have h := IsSemisimpleModule.jacobson_le_ker R R M (N ⧸ Q) (Q.mkQ.comp f)
  rintro _ ⟨x,hx,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero Q).mp (h hx)

/-- The radical of a submodule, viewed in the ambient module, is monotone. -/
theorem radicalWithin_mono [IsArtinian R M] : Monotone (radicalWithin (R := R) (M := M)) := by
  intro S T h
  have hrad := jacobson_map_le (Submodule.inclusion h)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨Submodule.inclusion h x,hrad ⟨x,hx,rfl⟩,rfl⟩

/-- A semisimple quotient of a submodule forces its radical into the quotient kernel. -/
theorem radicalWithin_le_of_semisimple_quotient (A B : Submodule R M)
    (h : IsSemisimpleModule R (A ⧸ B.comap A.subtype)) : radicalWithin A ≤ B := by
  letI := h
  have hz := IsSemisimpleModule.jacobson_le_ker R R A (A ⧸ B.comap A.subtype)
    (B.comap A.subtype).mkQ
  rintro _ ⟨x,hx,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero (B.comap A.subtype)).mp (hz hx)

/-- The radical series is contained in every descending filtration with semisimple successive quotients. -/
theorem series_le_of_semisimple_layers [IsArtinian R M] (F : ℕ → Submodule R M)
    (h₀ : F 0 = ⊤)
    (h : ∀ n, IsSemisimpleModule R (F n ⧸ (F (n+1)).comap (F n).subtype)) (n : ℕ) :
    series R M n ≤ F n := by
  induction n with
  | zero => rw [h₀]; exact le_top
  | succ n ih =>
    exact (radicalWithin_mono ih).trans (radicalWithin_le_of_semisimple_quotient (F n) (F (n+1)) (h n))

end BGG.LoewyRadicalSeries

