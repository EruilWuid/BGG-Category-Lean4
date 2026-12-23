import BGG.CategoryO.TranslationRootCosetWallAction
import BGG.CategoryO.AntidominantProjectiveDuality

/-! Iterating actual wall crossings carries a standard factor to any required label. -/

noncomputable section

namespace BGG.TranslationRootCosetSingleWall

open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetUpperClosure TranslationVermaFiltration TranslationCharacters
open Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical

attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "ξ" => lam + Center.rho H Δ
local notation "χ" => Center.centralCharacter H Δ lam
local notation "P" => system H (lam + Center.rho H Δ)
local notation "G" => rootCosetStabilizer H (lam + Center.rho H Δ)
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "J" => centralCategoryToO H Δ (Center.centralCharacter H Δ lam)
local notation "D" => CentralDuality.blockFunctor H Δ (Chevalley.rootAntiInvolution H Δ)
  (Chevalley.rootAntiInvolution_cartan H Δ) (Center.centralCharacter H Δ lam)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

/-- A list of actual Verma labels gives its actual character-lattice sum. -/
def labelCharacter (a : List G) : characterLattice H Δ :=
  (a.map (fun g => vermaCharacterBasis H Δ (Center.dotAction H Δ g.val lam))).sum

/-- A Verma has exactly its one character term. -/
theorem sourceVerma_character (g : G) :
    objCharacter H Δ ((J).obj (sourceVerma H Δ lam g)) = labelCharacter H Δ lam [g] := by
  simpa only [sourceVerma,labelCharacter,List.map_singleton,List.sum_singleton] using
    objCharacter_blockVerma H Δ χ (Center.dotAction H Δ g.val lam)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ (label H Δ lam g) lam))

/-- A constructive state containing two actual objects reached by the same wall crossings. -/
structure WallChainState (g : G) where
  X : CentralCategory H Δ χ
  Y : CentralCategory H Δ χ
  inclusion : Y ⟶ X
  mono_inclusion : Mono inclusion
  projective_X : Projective X
  flag : VermaFiltration (M := X.obj) H Δ
  Y_dual : Nonempty ((D).obj (Opposite.op Y) ≅ Y)
  labelsX : List G
  labelsY : List G
  character_X : objCharacter H Δ ((J).obj X) = labelCharacter H Δ lam labelsX
  character_Y : objCharacter H Δ ((J).obj Y) = labelCharacter H Δ lam labelsY
  sameLength : labelsX.length = labelsY.length
  mem_labelsX : g ∈ labelsX

/-- A wall crossing expands every character summand into its two paired labels. -/
theorem wall_character_list (B : (rationalPairing H).Base) (mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base)
    (hf : InFace H Δ lam mu C) (i : C.support)
    (hi : (mu+ρ) ((rootSystem H).coroot i.val.val)=0)
    (hu : ∀ j : C.support, (mu+ρ) ((rootSystem H).coroot j.val.val)=0 → j=i)
    (hr : ξ ((rootSystem H).coroot i.val.val) ≠ 0)
    (X : CentralCategory H Δ χ) (l : List G)
    (hx : objCharacter H Δ ((J).obj X) = labelCharacter H Δ lam l) :
    objCharacter H Δ ((J).obj ((wallCrossing H Δ lam mu h).obj X)) =
      labelCharacter H Δ lam (l.flatMap (fun g => [g,g*reflection H Δ lam C i])) := by
  let T := wallCrossing H Δ lam mu h
  letI : PreservesFiniteLimits T := (wall_exact H Δ lam mu h).1
  letI : PreservesFiniteColimits T := (wall_exact H Δ lam mu h).2
  obtain ⟨F,hF⟩ := exists_block_characterMap H Δ χ χ T
  have hVerma (g : G) : F (vermaCharacterBasis H Δ (Center.dotAction H Δ g.val lam)) =
      vermaCharacterBasis H Δ (Center.dotAction H Δ g.val lam) +
        vermaCharacterBasis H Δ (Center.dotAction H Δ (g*reflection H Δ lam C i).val lam) := by
    let A := sourceVerma H Δ lam g
    have he := (hF A).trans (wall_verma_character H Δ lam mu B h C hf i hi hu hr g)
    change F (objCharacter H Δ ((J).obj A)) = _ at he
    rwa [sourceVerma_character H Δ lam g,labelCharacter,List.map_singleton,List.sum_singleton] at he
  have hList (l : List G) : F (labelCharacter H Δ lam l) =
      labelCharacter H Δ lam (l.flatMap (fun g => [g,g*reflection H Δ lam C i])) := by
    induction l with
    | nil => simp [labelCharacter,map_zero]
    | cons g l ih =>
      simp only [labelCharacter,List.map_cons,List.sum_cons,map_add,List.flatMap_cons,List.map_append,List.sum_append]
      rw [hVerma]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      exact congrArg (fun a => (vermaCharacterBasis H Δ (Center.dotAction H Δ g.val lam) +
        vermaCharacterBasis H Δ (Center.dotAction H Δ (g*reflection H Δ lam C i).val lam)) + a) ih
  exact ((hF X).symm.trans (congrArg F hx)).trans (hList l)

/-- The lists of Verma terms double in length when crossing one wall. -/
theorem wall_list_length (C : (P).Base) (i : C.support) (l : List G) :
    (l.flatMap (fun g => [g,g*reflection H Δ lam C i])).length = 2*l.length := by
  induction l with
  | nil => simp
  | cons g l ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]; omega

/-- Advance the state across the given wall, including its actual mono, projective,
standard flag and duality data. -/
def wallChain_step (B : (rationalPairing H).Base) (mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam)) (C : (P).Base)
    (hf : InFace H Δ lam mu C) (i : C.support)
    (hi : (mu+ρ) ((rootSystem H).coroot i.val.val)=0)
    (hu : ∀ j : C.support, (mu+ρ) ((rootSystem H).coroot j.val.val)=0 → j=i)
    (hr : ξ ((rootSystem H).coroot i.val.val) ≠ 0)
    (g : G) (s : WallChainState H Δ lam g) :
    Nonempty (WallChainState H Δ lam (g*reflection H Δ lam C i)) := by
  let T := wallCrossing H Δ lam mu h
  letI : PreservesFiniteLimits T := (wall_exact H Δ lam mu h).1
  letI : Mono s.inclusion := s.mono_inclusion
  obtain ⟨F⟩ := wall_vermaFlag H Δ lam mu h s.X s.flag
  refine ⟨{
    X := T.obj s.X
    Y := T.obj s.Y
    inclusion := T.map s.inclusion
    mono_inclusion := T.map_mono s.inclusion
    projective_X := wall_projective H Δ lam mu h s.X s.projective_X
    flag := F
    Y_dual := wall_self_dual H Δ lam mu (τ) (Chevalley.rootAntiInvolution_cartan H Δ) h s.Y s.Y_dual
    labelsX := s.labelsX.flatMap (fun a => [a,a*reflection H Δ lam C i])
    labelsY := s.labelsY.flatMap (fun a => [a,a*reflection H Δ lam C i])
    character_X := wall_character_list H Δ lam B mu h C hf i hi hu hr s.X s.labelsX s.character_X
    character_Y := wall_character_list H Δ lam B mu h C hf i hi hu hr s.Y s.labelsY s.character_Y
    sameLength := by rw [wall_list_length H Δ lam C i,wall_list_length H Δ lam C i,s.sameLength]
    mem_labelsX := List.mem_flatMap.mpr ⟨g,s.mem_labelsX,by simp⟩ }⟩

/-- Every simple-root path is realized by actual wall crossings with the recorded state. -/
theorem wallChain_of_word (B : (rationalPairing H).Base) (C : (P).Base)
    (hreg : ∀ j : C.support, ∃ n : ℕ, 0<n ∧ ξ ((rootSystem H).coroot j.val.val) = (n:K))
    (g : G) (s : WallChainState H Δ lam g) (l : List C.support) :
    Nonempty (WallChainState H Δ lam (g*ambientWord H Δ lam C l)) := by
  induction l using List.reverseRecOn with
  | nil => simpa only [ambientWord,List.map_nil,List.prod_nil,mul_one] using (show Nonempty (WallChainState H Δ lam g) from ⟨s⟩)
  | append_singleton l i ih =>
    obtain ⟨t⟩ := ih
    obtain ⟨mu,h,hf,hi,hu⟩ := exists_compatible_target H Δ lam C hreg i
    obtain ⟨n,hn,hv⟩ := hreg i
    have hr : ξ ((rootSystem H).coroot i.val.val) ≠ 0 := by rw [hv]; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hword : ambientWord H Δ lam C (l++[i]) =
        ambientWord H Δ lam C l * reflection H Δ lam C i := by
      simp only [ambientWord,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [hword,← mul_assoc]
    exact wallChain_step H Δ lam B mu h C hf i hi hu hr _ t

end BGG.TranslationRootCosetSingleWall

