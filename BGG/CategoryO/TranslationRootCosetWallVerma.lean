import BGG.CategoryO.TranslationRootCosetSingleWall
import BGG.CategoryO.TranslationRootCosetFlag
import BGG.CategoryO.TwoStepVermaFlag
import BGG.CategoryO.TwoStepVermaHead

/-! The actual nonsplit Verma sequence for reverse translation from a single relative wall. -/

noncomputable section

namespace BGG.TranslationRootCosetSingleWall

open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetUpperClosure TranslationRootCosetProjective
open TranslationReverseVerma TranslationVermaFiltration Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam mu : H →ₗ[K] K)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "P" => system H (lam + Center.rho H Δ)
local notation "G" => rootCosetStabilizer H (lam + Center.rho H Δ)
local notation "W" => RootPairing.weylGroup (rootSystem H)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

/-- Reverse translation has no map to a simple killed by forward translation. -/
theorem reverse_hom_zero (h : Center.IntegralWeight H Δ (mu-lam))
    (A : CentralCategory H Δ (Center.centralCharacter H Δ mu)) (v : W)
    (hv : IsZero ((translation H Δ lam mu h).obj (orbitSimple H Δ lam v))) :
    let T' := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
    ∀ f : (T'.obj A).obj →ₗ[U] Verma.SimpleQuotient H Δ (Center.dotAction H Δ v.val lam), f = 0 := by
  let h' := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let T' := translation H Δ mu lam h'
  let X := orbitSimple H Δ lam v
  let a := TranslationAdjunction.adjunction H Δ mu lam h' h
  let e := linearAdjointHom (K := K) a A X
  change ∀ f : (T'.obj A).obj →ₗ[U] X.obj, f=0
  intro f
  let g : T'.obj A ⟶ X := ObjectProperty.homMk (ModuleCat.ofHom f)
  exact congrArg (fun g => g.hom.hom) (e.injective (hv.eq_of_tgt (e g) (e 0)))

/-- Humphreys 7.14(a): reverse translation from the actual single relative wall
gives the ordered, nonsplit two-Verma sequence. -/
theorem reverse_verma_sequence (B : (rationalPairing H).Base)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base) (hf : InFace H Δ lam mu C)
    (i : C.support)
    (hi : (mu+ρ) ((rootSystem H).coroot i.val.val) = 0)
    (hu : ∀ j : C.support, (mu+ρ) ((rootSystem H).coroot j.val.val) = 0 → j = i)
    (hr : (lam+ρ) ((rootSystem H).coroot i.val.val) ≠ 0)
    (g : G) (hg : upperWalls H Δ lam mu g) :
    let η := Center.dotAction H Δ g.val lam
    let ζ := Center.dotAction H Δ (g*reflection H Δ lam C i).val lam
    let A := blockVerma H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ g.val mu)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam g) mu))
    let T' := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
    let N := (T'.obj A).obj
    ∃ a : Verma.Space H Δ ζ →ₗ[U] N, ∃ p : N →ₗ[U] Verma.Space H Δ η,
      Function.Injective a ∧ Function.Surjective p ∧ Function.Exact a p ∧
      ¬ ∃ r : N →ₗ[U] Verma.Space H Δ ζ, r.comp a = LinearMap.id := by
  let v := g*reflection H Δ lam C i
  let η := Center.dotAction H Δ g.val lam
  let ζ := Center.dotAction H Δ v.val lam
  let h' := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let T' := translation H Δ mu lam h'
  let A := blockVerma H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ g.val mu)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam g) mu))
  obtain ⟨F,hF,hS⟩ := TranslationRootCosetFlag.reverse_flag H Δ B lam mu h h' C hf (label H Δ lam g)
  have hne : η ≠ ζ := (paired_source_ne H Δ lam C i hr g).symm
  have ht : Center.dotAction H Δ v.val mu = Center.dotAction H Δ g.val mu :=
    paired_target H Δ lam mu C i hi g
  have hη : F.multiplicity η = 1 := by
    have he := hF (label H Δ lam g)
    change F.multiplicity η = (if Center.dotAction H Δ g.val mu = Center.dotAction H Δ g.val mu then 1 else 0) at he
    rwa [if_pos rfl] at he
  have hζ : F.multiplicity ζ = 1 := by
    have he := hF (label H Δ lam v)
    change F.multiplicity ζ = (if Center.dotAction H Δ g.val mu = Center.dotAction H Δ v.val mu then 1 else 0) at he
    rwa [if_pos ht.symm] at he
  have hl (j : Fin F.length) : F.label j = η ∨ F.label j = ζ := by
    have hpos : F.multiplicity (F.label j) ≠ 0 := by
      letI : Nonempty {k : Fin F.length // F.label k = F.label j} := ⟨⟨j,rfl⟩⟩
      exact ne_of_gt (Nat.card_pos (α := {k : Fin F.length // F.label k = F.label j}))
    obtain ⟨t,he⟩ := hS (F.label j) hpos
    have hfib : Center.dotAction H Δ t.val mu = Center.dotAction H Δ g.val mu := by
      by_contra hn
      have hn' : Center.dotAction H Δ g.val mu ≠ Center.dotAction H Δ t.val mu := fun e => hn e.symm
      have hz := hF t
      change F.multiplicity (Center.dotAction H Δ t.val lam) =
        (if Center.dotAction H Δ g.val mu = Center.dotAction H Δ t.val mu then 1 else 0) at hz
      rw [he,if_neg hn'] at hz
      exact hpos hz
    let w : G := ⟨t.val,mem_of_target_eq H Δ lam mu h g t hfib⟩
    have hw : Center.dotAction H Δ w.val lam = F.label j := he
    rcases (fiber_iff H Δ lam mu h C hf i hi hu g w).mp hfib with hwg | hwv
    · rw [hwg] at hw
      exact Or.inl hw.symm
    · rw [hwv] at hw
      exact Or.inr hw.symm
  have hzero := paired_isZero H Δ lam mu B h C hf i hi hr g hg
  exact StandardFiltration.two_step_nonsplit H Δ F η ζ hne hη hζ hl
    (reverse_hom_zero H Δ lam mu h A (label H Δ lam v) hzero)

/-- The actual relative wall-crossing endofunctor translates into the wall and back. -/
def wallCrossing (h : Center.IntegralWeight H Δ (mu-lam)) :
    CentralCategory H Δ (Center.centralCharacter H Δ lam) ⥤
      CentralCategory H Δ (Center.centralCharacter H Δ lam) :=
  translation H Δ lam mu h ⋙ translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)

/-- The value on any actual Verma is the reverse translation of its target Verma.
In a single-wall fiber this identifies it with the middle term of the nonsplit sequence. -/
theorem wallCrossing_verma_iso (B : (rationalPairing H).Base)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base) (hf : InFace H Δ lam mu C)
    (w : W) :
    let A := blockVerma H Δ (Center.centralCharacter H Δ lam) (Center.dotAction H Δ w.val lam)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))
    let D := blockVerma H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ w.val mu)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
    Nonempty ((wallCrossing H Δ lam mu h).obj A ≅
      (translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)).obj D) := by
  obtain ⟨e⟩ := TranslationRootCosetVerma.translated_verma H Δ B lam mu h C hf w
  exact ⟨(translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)).mapIso e⟩

/-- The middle term of the single relative wall sequence has the simple surviving
head and is indecomposable. -/
theorem reverse_verma_head (B : (rationalPairing H).Base)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base) (hf : InFace H Δ lam mu C)
    (i : C.support)
    (hi : (mu+ρ) ((rootSystem H).coroot i.val.val) = 0)
    (hu : ∀ j : C.support, (mu+ρ) ((rootSystem H).coroot j.val.val) = 0 → j = i)
    (hr : (lam+ρ) ((rootSystem H).coroot i.val.val) ≠ 0)
    (g : G) (hg : upperWalls H Δ lam mu g) :
    let η := Center.dotAction H Δ g.val lam
    let A := blockVerma H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ g.val mu)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam g) mu))
    let T' := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
    let N := (T'.obj A).obj
    Nonempty ((N ⧸ Module.jacobson U N) ≃ₗ[U] Verma.SimpleQuotient H Δ η) ∧
      ModuleIndecomposable U N := by
  let v := g*reflection H Δ lam C i
  let η := Center.dotAction H Δ g.val lam
  let ζ := Center.dotAction H Δ v.val lam
  let T' := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
  let A := blockVerma H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ g.val mu)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam g) mu))
  obtain ⟨a,p,_,hp,he,_⟩ := reverse_verma_sequence H Δ lam mu B h C hf i hi hu hr g hg
  have hzero := paired_isZero H Δ lam mu B h C hf i hi hr g hg
  exact StandardFiltration.two_step_head H Δ (T'.obj A).property.1 η ζ a p hp he
    (reverse_hom_zero H Δ lam mu h A (label H Δ lam v) hzero)

/-- Reverse translation of a simple is self-dual for an arbitrary compatible pair. -/
theorem reverse_simple_self_dual (τ : LieAntiInvolution K L) (hτ : ∀ a : H, τ.toLinearMap a = a)
    (h : Center.IntegralWeight H Δ (mu-lam)) (w : W) :
    let T' := translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
    let Z := T'.obj (orbitSimple H Δ mu w)
    Nonempty ((CentralDuality.blockFunctor H Δ τ hτ (Center.centralCharacter H Δ lam)).obj
      (Opposite.op Z) ≅ Z) := by
  let h' := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let T' := translation H Δ mu lam h'
  let X := orbitSimple H Δ mu w
  let ψ := Center.centralCharacter H Δ mu
  let J := centralCategoryToO H Δ ψ
  let D := CentralDuality.blockFunctor H Δ τ hτ ψ
  let e : D.obj (Opposite.op X) ≅ X := J.preimageIso
    (StandardFiltrationCriterion.simpleDualIso H Δ τ hτ (Center.dotAction H Δ w.val mu))
  let d := (TranslationDuality.translationDualIso H Δ τ hτ mu lam h').app (Opposite.op X)
  exact ⟨d.symm ≪≫ T'.mapIso e⟩

end BGG.TranslationRootCosetSingleWall

