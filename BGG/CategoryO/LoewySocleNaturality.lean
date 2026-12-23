import BGG.CategoryO.LoewySeriesComparison

/-! Ordinary morphisms preserve the socle series and induce morphisms on the socle layers. -/

noncomputable section

namespace BGG.LoewySocleSeries

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A linear map sends the socle into the socle of the target. -/
theorem map_socle_le (f : M →ₗ[R] N) : (socle R M).map f ≤ socle R N := by
  letI := socle_semisimple (R := R) (M := M)
  let g := f.comp (socle R M).subtype
  haveI : IsSemisimpleModule R g.range :=
    IsSemisimpleModule.of_surjective g.rangeRestrict (fun ⟨_,x,hx⟩ => ⟨x,Subtype.ext hx⟩)
  rintro _ ⟨x,hx,rfl⟩
  exact semisimple_le_socle g.range ⟨⟨x,hx⟩,rfl⟩

/-- Every morphism sends each step of the increasing socle series into the
corresponding step of the target socle series. -/
theorem map_series_le (f : M →ₗ[R] N) (n : ℕ) :
    (series R M n).map f ≤ series R N n := by
  induction n with
  | zero =>
    change (⊥ : Submodule R M).map f ≤ ⊥
    rw [Submodule.map_bot]
  | succ n ih =>
    let P := series R M n
    let Q := series R N n
    have h : P ≤ Q.comap f := Submodule.map_le_iff_le_comap.mp ih
    let g := P.mapQ Q f h
    change (socleAbove P).map f ≤ socleAbove Q
    rintro _ ⟨x,hx,rfl⟩
    change Q.mkQ (f x) ∈ socle R (N ⧸ Q)
    have hx' : P.mkQ x ∈ socle R (M ⧸ P) := hx
    exact map_socle_le g ⟨P.mkQ x,hx',rfl⟩

/-- Restrict a morphism to one step of the socle series. -/
def stepMap (f : M →ₗ[R] N) (n : ℕ) : series R M n →ₗ[R] series R N n :=
  (f.comp (series R M n).subtype).codRestrict _ (fun x => map_series_le f n ⟨x.val,x.property,rfl⟩)

/-- A morphism induces an actual linear map of the successive semisimple socle layers. -/
def layerMap (f : M →ₗ[R] N) (n : ℕ) :
    (series R M (n+1) ⧸ (series R M n).comap (series R M (n+1)).subtype) →ₗ[R]
      (series R N (n+1) ⧸ (series R N n).comap (series R N (n+1)).subtype) :=
  ((series R M n).comap (series R M (n+1)).subtype).mapQ
    ((series R N n).comap (series R N (n+1)).subtype) (stepMap f (n+1))
    (fun x hx => map_series_le f n ⟨x.val,hx,rfl⟩)

end BGG.LoewySocleSeries
