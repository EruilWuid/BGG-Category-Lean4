import BGG.CategoryO.TranslationVermaDetection
import BGG.CategoryO.CentralCosetProjector

/-! Test locally on Verma modules and then glue natural isomorphisms
over the finitely many root cosets of a generalized central category. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationComposition
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetUpperClosure TranslationRootCosetProjective
open TranslationReverseVerma TranslationVermaFiltration TranslationCharacters
open TranslationWallRoundTrip Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "Wt" => H →ₗ[K] K
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "χ" => Center.centralCharacter H Δ
local notation "B₀" => RationalRootBaseTransport.base (rootSystem H) Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "dot" => Center.dotAction H Δ
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

open TranslationExercises
attribute [local instance] TranslationHomological.translation_left TranslationHomological.translation_right
local notation "C" => fun t => CentralCategory H Δ (Center.centralCharacter H Δ t)
local notation "incl" => fun t => centralCategoryToO H Δ (Center.centralCharacter H Δ t)
local notation "ch" => objCharacter H Δ
local notation "V" => TranslationVermaFiltration.orbitVerma H Δ
local notation "S" => TranslationIntegralEquivalence.orbitSimple H Δ
local notation "T" => TranslationFunctors.translation H Δ
local notation "compat" => Center.IntegralWeight H Δ
local notation "rev" => TranslationAdjunction.reverseCompatible H Δ
local notation "q" => rootCosetOf H

variable (lam ν : H →ₗ[K] K)
  {F G : CentralCategory H Δ (Center.centralCharacter H Δ lam) ⥤
    CentralCategory H Δ (Center.centralCharacter H Δ ν)}
local notation "P" => part H Δ lam
local notation "Wq" => fun w : RootPairing.weylGroup (rootSystem H) =>
  rootCosetOf H (Center.dotAction H Δ (Subtype.val w) lam)


omit [IsAlgClosed K] in
theorem transport_app (a : F ⟶ G) {X Y : (C) lam} (e : X ≅ Y) (hy : IsIso (a.app Y)) :
    IsIso (a.app X) := by
  have he : a.app X = F.map e.hom ≫ a.app Y ≫ G.map e.inv := by
    rw [← Category.assoc,a.naturality,Category.assoc,← G.map_comp,e.hom_inv_id,G.map_id,Category.comp_id]
  rw [he]
  infer_instance

abbrev Cosets := Set.range (Wq)

instance cosetsFinite : Finite (Cosets H Δ lam) := by
  let := Center.rootAutomorphism_finite (rootSystem H)
  exact (Set.finite_range (Wq)).to_subtype

def extendMap (r : RootCoset H) (e : P r ⋙ F ≅ P r ⋙ G) : F ⟶ G where
  app X := F.map ((onto H Δ lam r).app X) ≫ e.hom.app X ≫ G.map ((into H Δ lam r).app X)
  naturality X Y f := by
    have h₁ : f ≫ (onto H Δ lam r).app Y = (onto H Δ lam r).app X ≫ (P r).map f :=
      (onto H Δ lam r).naturality f
    have h₂ : (P r).map f ≫ (into H Δ lam r).app Y = (into H Δ lam r).app X ≫ f :=
      (into H Δ lam r).naturality f
    have he : F.map ((P r).map f) ≫ e.hom.app Y = e.hom.app X ≫ G.map ((P r).map f) :=
      e.hom.naturality f
    rw [← Category.assoc,← F.map_comp,h₁,F.map_comp,Category.assoc,← Category.assoc (F.map ((P r).map f)),
      he,Category.assoc,← G.map_comp,h₂,G.map_comp]
    simp only [Category.assoc]

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem on_part (r : RootCoset H) (a : F ⟶ G)
    (hv : ∀ w : W, (Wq) w = r → IsIso (a.app (V lam w))) :
    Nonempty (P r ⋙ F ≅ P r ⋙ G) := by
  let e := Functor.whiskerLeft (P r) a
  have he (w : W) : IsIso (e.app (V lam w)) := by
    change IsIso (a.app ((P r).obj _))
    by_cases hw : (Wq) w = r
    · let := (verma_part_iso H Δ lam r w hw).1
      exact transport_app H Δ lam ν a (asIso ((into H Δ lam r).app _)) (hv w hw)
    · have hz := verma_other_zero H Δ lam r w hw
      exact (Functor.map_isZero F hz).isIso (Functor.map_isZero G hz) _
  let := iso_of_verma_test H Δ lam ν e he
  exact ⟨asIso e⟩

theorem glue (h : ∀ r : Cosets H Δ lam, Nonempty (P r.val ⋙ F ≅ P r.val ⋙ G)) :
    Nonempty (F ≅ G) := by
  let := Fintype.ofFinite (Cosets H Δ lam)
  let e := fun r => (h r).some
  let a := fun r => extendMap H Δ lam ν _ (e r)
  let b : F ⟶ G :=
    { app := fun X => ∑ r, (a r).app X
      naturality := fun X Y f => by
        rw [Preadditive.comp_sum,Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun r _ => (a r).naturality f }
  have hv (w : W) : IsIso (b.app (V lam w)) := by
    let r : Cosets H Δ lam := ⟨(Wq) w,w,rfl⟩
    have he : b.app (V lam w) = (a r).app (V lam w) := by
      apply Finset.sum_eq_single r
      · intro t _ ht
        have hn : (Wq) w ≠ t.val := fun h' => ht (Subtype.ext h'.symm)
        have hz := verma_other_zero H Δ lam t.val w hn
        have hzero : (e t).hom.app (V lam w) = 0 := (Functor.map_isZero F hz).eq_of_src _ _
        change _ ≫ (e t).hom.app (V lam w) ≫ _ = 0
        rw [hzero,zero_comp,comp_zero]
      · simp
    rw [he]
    obtain ⟨hi,ho⟩ := verma_part_iso H Δ lam r.val w rfl
    change IsIso (F.map ((onto H Δ lam r.val).app (V lam w)) ≫ (e r).hom.app (V lam w) ≫
      G.map ((into H Δ lam r.val).app (V lam w)))
    infer_instance
  let := iso_of_verma_test H Δ lam ν b hv
  exact ⟨asIso b⟩

end BGG.TranslationComposition
