import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

noncomputable section
namespace BGG.CoresolutionExtShift
open CategoryTheory CategoryTheory.Abelian
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C]

/-- A nonzero class survives one connecting map when the preceding middle Ext vanishes. -/
theorem connecting_ne_zero (X : C) {S : ShortComplex C} (hS : S.ShortExact) {k : ℕ}
    (h : Subsingleton (Ext X S.X₂ k)) (a : Ext X S.X₃ k) (ha : a ≠ 0) :
    a.comp hS.extClass (rfl : k+1=k+1) ≠ 0 := by
  intro hz
  obtain ⟨b,hb⟩ := Ext.covariant_sequence_exact₃ X hS a rfl hz
  have hzero := @Subsingleton.elim _ h b 0
  exact ha (by simpa only [hzero, Ext.zero_comp] using hb.symm)

/-- A finite window of a coresolution detects a class at the isolated Hom degree.
Only the short exact rows through degree d and monicity of the following inclusion are used. -/
theorem nonzero_of_isolated_hom (X : C) (Z T : ℕ → C)
    (i : ∀ j, Z j ⟶ T j) (p : ∀ j, T j ⟶ Z (j+1))
    (w : ∀ j, i j ≫ p j = 0) (d : ℕ)
    (hs : ∀ j ≤ d, (ShortComplex.mk (i j) (p j) (w j)).ShortExact)
    (hmono : Mono (i (d+1)))
    (hacyclic : ∀ j < d, ∀ k : ℕ, Subsingleton (Ext X (T j) (k+1)))
    (hbefore : ∀ j < d, Subsingleton (X ⟶ T j))
    (hafter : Subsingleton (X ⟶ T (d+1)))
    (f : X ⟶ T d) (hf : f ≠ 0) : ∃ e : Ext X (Z 0) d, e ≠ 0 := by
  letI := hmono
  have hz : f ≫ p d = 0 := by
    apply (cancel_mono (i (d+1))).mp
    exact @Subsingleton.elim _ hafter _ _
  have hcomp : (Ext.mk₀ f).comp (Ext.mk₀ (p d)) (add_zero 0) = 0 := by
    simpa using congrArg Ext.mk₀ hz
  obtain ⟨a,ha⟩ := Ext.covariant_sequence_exact₂ X (hs d le_rfl) (Ext.mk₀ f) hcomp
  have hane : a ≠ 0 := by
    intro h
    apply hf
    apply (Ext.mk₀_bijective X (T d)).1
    simpa [h] using ha.symm
  have shift (k : ℕ) : ∀ j, j+k=d → ∃ e : Ext X (Z j) k, e ≠ 0 := by
    induction k with
    | zero =>
      intro j hj
      have h : j = d := by omega
      subst j
      exact ⟨a,hane⟩
    | succ k ih =>
      intro j hj
      have hjd : j<d := by omega
      obtain ⟨b,hb⟩ := ih (j+1) (by omega)
      have hv : Subsingleton (Ext X (T j) k) := by
        cases k with
        | zero =>
          letI := hbefore j hjd
          exact (Ext.homEquiv₀ (X := X) (Y := T j)).injective.subsingleton
        | succ k => exact hacyclic j hjd k
      exact ⟨_, connecting_ne_zero X (hs j hjd.le) hv b hb⟩
  exact shift d 0 (by omega)

end BGG.CoresolutionExtShift
