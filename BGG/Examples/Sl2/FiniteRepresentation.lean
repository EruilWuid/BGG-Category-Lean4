import BGG.Examples.Sl2.Quotient
import BGG.Examples.Sl2.FiniteQuotient
import Mathlib.Algebra.Lie.Semisimple.Defs

noncomputable section
namespace BGG.Sl2.Verma
attribute [local instance 100] LieRing.ofAssociativeRing

theorem finite_cartan_raise (m : ℕ) :
    finiteCartan m * finiteRaise m - finiteRaise m * finiteCartan m =
      (2 : ℂ) • finiteRaise m := by
  apply LinearMap.ext
  intro w
  obtain ⟨a, rfl⟩ := truncate_surjective m w
  have hh := congrArg (truncate m) (LinearMap.congr_fun (cartan_raise (m : ℂ)) a)
  simpa only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    map_sub, map_smul, truncate_cartan, truncate_raise] using hh

theorem finite_cartan_lower (m : ℕ) :
    finiteCartan m * finiteLower m - finiteLower m * finiteCartan m =
      (-2 : ℂ) • finiteLower m := by
  apply LinearMap.ext
  intro w
  obtain ⟨a, rfl⟩ := truncate_surjective m w
  have hh := congrArg (truncate m) (LinearMap.congr_fun (cartan_lower (m : ℂ)) a)
  simpa only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    map_sub, map_smul, truncate_cartan, truncate_lower] using hh

theorem finite_raise_lower (m : ℕ) :
    finiteRaise m * finiteLower m - finiteLower m * finiteRaise m = finiteCartan m := by
  apply LinearMap.ext
  intro w
  obtain ⟨a, rfl⟩ := truncate_surjective m w
  have hh := congrArg (truncate m) (LinearMap.congr_fun (raise_lower (m : ℂ)) a)
  simpa only [LinearMap.sub_apply, Module.End.mul_apply,
    map_sub, truncate_cartan, truncate_lower, truncate_raise] using hh

/-- The finite highest-weight representation of highest weight m. -/
def finiteRepresentation (m : ℕ) : Algebra →ₗ⁅ℂ⁆ Module.End ℂ (FiniteSpace m) :=
  BGG.Sl2.representation (finiteCartan m) (finiteRaise m) (finiteLower m)
    (finite_cartan_raise m) (finite_cartan_lower m) (finite_raise_lower m)

@[simp] theorem finiteRepresentation_e (m : ℕ) : finiteRepresentation m e = finiteRaise m :=
  BGG.Sl2.representation_e _ _ _ _ _ _
@[simp] theorem finiteRepresentation_f (m : ℕ) : finiteRepresentation m f = finiteLower m :=
  BGG.Sl2.representation_f _ _ _ _ _ _
@[simp] theorem finiteRepresentation_h (m : ℕ) : finiteRepresentation m h = finiteCartan m :=
  BGG.Sl2.representation_h _ _ _ _ _ _

instance finiteLieRingModule (m : ℕ) : LieRingModule Algebra (FiniteSpace m) :=
  LieRingModule.compLieHom (FiniteSpace m) (finiteRepresentation m)

instance finiteLieModule (m : ℕ) : LieModule ℂ Algebra (FiniteSpace m) :=
  LieModule.compLieHom (FiniteSpace m) (finiteRepresentation m)

@[simp] theorem finite_lie_apply (m : ℕ) (x : Algebra) (w : FiniteSpace m) :
    ⁅x, w⁆ = finiteRepresentation m x w := rfl

/-- Simplicity in mathlib's standard Lie-module vocabulary. -/
theorem finite_irreducible (m : ℕ) : LieModule.IsIrreducible ℂ Algebra (FiniteSpace m) := by
  apply LieModule.IsIrreducible.mk
  intro N hN
  have hE : ∀ w ∈ N.toSubmodule, finiteRaise m w ∈ N.toSubmodule := by
    intro w hw
    simpa using N.lie_mem (x := e) hw
  have hF : ∀ w ∈ N.toSubmodule, finiteLower m w ∈ N.toSubmodule := by
    intro w hw
    simpa using N.lie_mem (x := f) hw
  rcases finite_simple m N.toSubmodule hE hF with hb | ht
  · exact (hN (by ext w; change w ∈ N.toSubmodule ↔ w ∈ (⊥ : Submodule ℂ (FiniteSpace m)); rw [hb])).elim
  · ext w
    change w ∈ N.toSubmodule ↔ w ∈ (⊤ : Submodule ℂ (FiniteSpace m))
    rw [ht]

theorem finiteSpace_finrank (m : ℕ) : Module.finrank ℂ (FiniteSpace m) = m + 1 := by
  simp [FiniteSpace]

theorem truncate_representation (m : ℕ) (x : Algebra) (w : Space) :
    truncate m (representation (m : ℂ) x w) = finiteRepresentation m x (truncate m w) := by
  rw [BGG.Sl2.decompose x]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    representation_h, representation_e, representation_f,
    finiteRepresentation_h, finiteRepresentation_e, finiteRepresentation_f,
    truncate_cartan, truncate_raise, truncate_lower]

end BGG.Sl2.Verma

