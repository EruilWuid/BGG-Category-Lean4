import BGG.CategoryO.TwoWeightSubquotients

/-! Distinguishing all five candidates without assuming any pairwise exclusions beyond the two heads. -/
set_option Elab.async false
noncomputable section
namespace BGG.TwoWeight
open CategoryTheory Module
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {H N : LieSubalgebra K L} [LieRing.IsNilpotent H]
local notation "U" => UniversalEnvelopingAlgebra K L
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {S T A B D : CategoryO.{u,u,u} K L H N}

/-- The ten pairwise exclusions, in the order S,T,A,D,B. -/
def DistinctFive (S T A D B : CategoryO.{u,u,u} K L H N) : Prop :=
  (¬ Nonempty (S ≅ T)) ∧ (¬ Nonempty (S ≅ A)) ∧ (¬ Nonempty (S ≅ D)) ∧
  (¬ Nonempty (S ≅ B)) ∧ (¬ Nonempty (T ≅ A)) ∧ (¬ Nonempty (T ≅ D)) ∧
  (¬ Nonempty (T ≅ B)) ∧ (¬ Nonempty (A ≅ D)) ∧ (¬ Nonempty (A ≅ B)) ∧ ¬ Nonempty (D ≅ B)

theorem no_iso_simple [IsSimpleModule U S.obj] (ha : ¬ IsSimpleModule U A.obj) :
    ¬ Nonempty (S ≅ A) := by
  rintro ⟨e⟩
  let a : A.obj ≃ₗ[U] S.obj := ((categoryOInclusion K L H N).mapIso e.symm).toLinearEquiv
  exact ha (IsSimpleModule.congr a)

theorem ker_ne_top_of_onto [Nontrivial S.obj] (g : A ⟶ S) (hg : Function.Surjective g.hom.hom) :
    g.hom.hom.ker ≠ ⊤ := by
  intro ht
  obtain ⟨s,hs⟩ := exists_ne (0 : S.obj)
  obtain ⟨a,rfl⟩ := hg s
  apply hs
  exact (show a ∈ g.hom.hom.ker by rw [ht]; trivial)

variable [Nontrivial T.obj]

theorem Diagram.inc_proper (d : Diagram S T A B D) : d.inc.hom.hom.range ≠ ⊤ := by
  rw [← d.exact]
  exact ker_ne_top_of_onto d.right d.surj_right

theorem Diagram.dual_structure (d : Diagram S T A B D) :
    ModuleIndecomposable U D.obj ∧ ¬ IsSimpleModule U D.obj :=
  intermediate_quotient _ d.inc_proper d.max_right _ d.surj_drop d.drop_lt

theorem Diagram.small_not_injective [Nontrivial A.obj]
    (d : Diagram S T A B D) (hb : ModuleIndecomposable U B.obj) : ¬ Injective A := by
  intro ha
  let : Mono d.inc := (categoryO_mono_iff_injective H N d.inc).mpr d.mono_inc
  obtain ⟨r,hr⟩ := Injective.factors (𝟙 A) d.inc
  have hs := (rigid_retract hb d.inc.hom.hom r.hom.hom
    (fun x => congrArg (fun f : A ⟶ A => f.hom.hom x) hr)).1
  exact d.inc_proper (LinearMap.range_eq_top.mpr hs)

theorem Diagram.dual_not_projective (d : Diagram S T A B D)
    (hb : ModuleIndecomposable U B.obj) : ¬ Projective D := by
  intro hd
  let : Nontrivial D.obj := d.dual_structure.1.1
  obtain ⟨l,hl⟩ := section_of_projective (X := B) hd d.drop.hom.hom d.surj_drop
  exact d.drop_ker (LinearMap.ker_eq_bot.mpr (rigid_retract hb l d.drop.hom.hom hl).2)

theorem Diagram.distinct [Nontrivial S.obj] [IsSimpleModule U S.obj] [IsSimpleModule U T.obj]
    [Nontrivial A.obj] (d : Diagram S T A B D)
    (hb : ModuleIndecomposable U B.obj) (hne : ¬ Nonempty (S ≅ T)) :
    DistinctFive S T A D B := by
  have hnA := not_simple_with_proper _ d.atom.ne_bot (ker_ne_top_of_onto d.left d.surj_left)
  have hnB := not_simple_with_proper _ d.drop_lt.ne_bot d.inc_proper
  have hnD := d.dual_structure.2
  refine ⟨hne,no_iso_simple hnA,no_iso_simple hnD,no_iso_simple hnB,
    no_iso_simple hnA,no_iso_simple hnD,no_iso_simple hnB,?_,?_,?_⟩
  · rintro ⟨e⟩
    exact d.small_not_injective hb (Injective.of_iso e.symm d.dual_injective)
  · rintro ⟨e⟩
    exact d.small_not_injective hb (Injective.of_iso e.symm d.big_injective)
  · rintro ⟨e⟩
    exact d.dual_not_projective hb (Projective.of_iso e.symm d.big_projective)

end BGG.TwoWeight
