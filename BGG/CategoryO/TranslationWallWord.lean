import BGG.CategoryO.TranslationSimpleWallWeight
import BGG.CategoryO.TranslationRootCosetFlag
import BGG.CategoryO.TranslationHomological
import BGG.CategoryO.TranslationCharacters

/-! Actual iterated integral wall crossings and their expansions in standard characters. -/

noncomputable section

namespace BGG.TranslationWallWord

open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO TranslationFunctors TranslationVermaFiltration TranslationCharacters
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K)

local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "χ" => Center.centralCharacter H Δ lam
local notation "C" => CentralCategory H Δ (Center.centralCharacter H Δ lam)
local notation "J" => centralCategoryToO H Δ (Center.centralCharacter H Δ lam)
local notation "s" => Weight.weylSimple H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

/-- The actual integral wall crossing at the selected node of the regular dominant chamber. -/
def atSimple (hd : DominantIntegral H Δ lam) (i : Δ.support) : C ⥤ C :=
  TranslationSingleWall.wallCrossing H Δ lam (TranslationSimpleWallWeight.wallWeight H Δ lam i)
    (Center.integralWeight_of_dominantIntegral H Δ hd)
    (TranslationSimpleWallWeight.wall_integral H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd) i)

/-- The Verma character transforms into exactly the pair given by simple right multiplication. -/
theorem atSimple_verma (hd : DominantIntegral H Δ lam) (i : Δ.support) (w : W) :
    objCharacter H Δ ((J).obj ((atSimple H Δ lam hd i).obj (orbitVerma H Δ lam w))) =
      vermaCharacterBasis H Δ (Center.dotAction H Δ w.val lam) +
        vermaCharacterBasis H Δ (Center.dotAction H Δ (w * s i).val lam) := by
  obtain ⟨hf,hi,hu⟩ := TranslationSimpleWallWeight.setup H Δ lam hd i
  apply Subtype.ext
  change BGG.formalCharacter H ((atSimple H Δ lam hd i).obj (orbitVerma H Δ lam w)).obj =
    (vermaCharacterBasis H Δ (Center.dotAction H Δ w.val lam)).val+
      (vermaCharacterBasis H Δ (Center.dotAction H Δ (w*s i).val lam)).val
  rw [vermaCharacterBasis_val,vermaCharacterBasis_val]
  exact TranslationSingleWall.wallCrossing_verma_character H Δ lam _ hd
    (TranslationSimpleWallWeight.wall_integral H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd) i)
    i hf hi hu w

theorem atSimple_exact (hd : DominantIntegral H Δ lam) (i : Δ.support) :
    PreservesFiniteLimits (atSimple H Δ lam hd i) ∧ PreservesFiniteColimits (atSimple H Δ lam hd i) := by
  let h := Center.integralWeight_sub H Δ
    (TranslationSimpleWallWeight.wall_integral H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd) i)
    (Center.integralWeight_of_dominantIntegral H Δ hd)
  let mu := TranslationSimpleWallWeight.wallWeight H Δ lam i
  let h' := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let T := translation H Δ lam mu h
  let R := translation H Δ mu lam h'
  let a := TranslationAdjunction.adjunction H Δ lam mu h h'
  let b := TranslationAdjunction.adjunction H Δ mu lam h' h
  letI : T.IsRightAdjoint := b.isRightAdjoint
  letI : T.IsLeftAdjoint := a.isLeftAdjoint
  letI : R.IsRightAdjoint := a.isRightAdjoint
  letI : R.IsLeftAdjoint := b.isLeftAdjoint
  exact ⟨inferInstanceAs (PreservesFiniteLimits (T ⋙ R)),inferInstanceAs (PreservesFiniteColimits (T ⋙ R))⟩

theorem atSimple_projective (hd : DominantIntegral H Δ lam) (i : Δ.support) (X : C) (hX : Projective X) :
    Projective ((atSimple H Δ lam hd i).obj X) := by
  let h := Center.integralWeight_sub H Δ
    (TranslationSimpleWallWeight.wall_integral H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd) i)
    (Center.integralWeight_of_dominantIntegral H Δ hd)
  let mu := TranslationSimpleWallWeight.wallWeight H Δ lam i
  exact TranslationHomological.translation_projective H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
    ((translation H Δ lam mu h).obj X) (TranslationHomological.translation_projective H Δ lam mu h X hX)

theorem atSimple_flag (hd : DominantIntegral H Δ lam) (i : Δ.support) (X : C)
    (F : VermaFiltration (M := X.obj) H Δ) :
    Nonempty (VermaFiltration (M := ((atSimple H Δ lam hd i).obj X).obj) H Δ) := by
  let h := Center.integralWeight_sub H Δ
    (TranslationSimpleWallWeight.wall_integral H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd) i)
    (Center.integralWeight_of_dominantIntegral H Δ hd)
  let mu := TranslationSimpleWallWeight.wallWeight H Δ lam i
  obtain ⟨G⟩ := TranslationRootCosetFlag.translation_flag H Δ lam mu h X F
  exact TranslationRootCosetFlag.translation_flag H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
    ((translation H Δ lam mu h).obj X) G

/-- The actual composition of integral wall crossings in the specified order. -/
def word (hd : DominantIntegral H Δ lam) : List Δ.support → C ⥤ C
  | [] => 𝟭 C
  | i::w => atSimple H Δ lam hd i ⋙ word hd w

/-- Expand a standard-label list by adjoining each simple right translate at each step. -/
def expand : List Δ.support → List W → List W
  | [], l => l
  | i::w, l => expand w (l.flatMap fun a => [a,a*s i])

/-- The actual character lattice element assigned to a list of standard labels. -/
def listCharacter (l : List W) : characterLattice H Δ :=
  (l.map fun w => vermaCharacterBasis H Δ (Center.dotAction H Δ w.val lam)).sum

theorem atSimple_listCharacter (hd : DominantIntegral H Δ lam) (i : Δ.support)
    (X : C) (l : List W) (hx : objCharacter H Δ ((J).obj X) = listCharacter H Δ lam l) :
    objCharacter H Δ ((J).obj ((atSimple H Δ lam hd i).obj X)) =
      listCharacter H Δ lam (l.flatMap fun w => [w,w*s i]) := by
  letI : PreservesFiniteLimits (atSimple H Δ lam hd i) := (atSimple_exact H Δ lam hd i).1
  letI : PreservesFiniteColimits (atSimple H Δ lam hd i) := (atSimple_exact H Δ lam hd i).2
  obtain ⟨p,hp⟩ := exists_block_characterMap H Δ χ χ (atSimple H Δ lam hd i)
  have hv (w : W) :
      p (vermaCharacterBasis H Δ (Center.dotAction H Δ w.val lam)) =
        vermaCharacterBasis H Δ (Center.dotAction H Δ w.val lam)+
          vermaCharacterBasis H Δ (Center.dotAction H Δ (w*s i).val lam) := by
    have he : objCharacter H Δ ((J).obj (orbitVerma H Δ lam w)) =
        vermaCharacterBasis H Δ (Center.dotAction H Δ w.val lam) :=
      objCharacter_blockVerma H Δ χ _ (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))
    exact (congrArg p he).symm.trans ((hp (orbitVerma H Δ lam w)).trans (atSimple_verma H Δ lam hd i w))
  have hl (l : List W) : p (listCharacter H Δ lam l) =
      listCharacter H Δ lam (l.flatMap fun w => [w,w*s i]) := by
    induction l with
    | nil => simp [listCharacter]
    | cons w l ih =>
      simp only [listCharacter,List.map_cons,List.sum_cons,map_add,List.flatMap_cons,List.map_append,List.sum_append,listCharacter] at ih ⊢
      rw [hv,ih]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  exact ((hp X).symm.trans (congrArg p hx)).trans (hl l)

/-- Iteration on an actual object implements exactly the word expansion of its Verma character. -/
theorem word_listCharacter (hd : DominantIntegral H Δ lam) (w : List Δ.support)
    (X : C) (l : List W) (hx : objCharacter H Δ ((J).obj X) = listCharacter H Δ lam l) :
    objCharacter H Δ ((J).obj ((word H Δ lam hd w).obj X)) = listCharacter H Δ lam (expand H Δ w l) := by
  induction w generalizing X l with
  | nil => exact hx
  | cons i w ih => exact ih ((atSimple H Δ lam hd i).obj X) _ (atSimple_listCharacter H Δ lam hd i X l hx)

theorem word_projective (hd : DominantIntegral H Δ lam) (w : List Δ.support) (X : C) (hX : Projective X) :
    Projective ((word H Δ lam hd w).obj X) := by
  induction w generalizing X with
  | nil => exact hX
  | cons i w ih => exact ih _ (atSimple_projective H Δ lam hd i X hX)

theorem word_flag (hd : DominantIntegral H Δ lam) (w : List Δ.support) (X : C)
    (F : VermaFiltration (M := X.obj) H Δ) :
    Nonempty (VermaFiltration (M := ((word H Δ lam hd w).obj X).obj) H Δ) := by
  induction w generalizing X with
  | nil => exact ⟨F⟩
  | cons i w ih =>
    obtain ⟨G⟩ := atSimple_flag H Δ lam hd i X F
    exact ih _ G

/-- A word of wall crossings doubles the number of standard factors at every step. -/
theorem expand_length (w : List Δ.support) (l : List W) :
    (expand H Δ w l).length = 2^w.length*l.length := by
  have h (i : Δ.support) (l : List W) : (l.flatMap fun v => [v,v*s i]).length = 2*l.length := by
    induction l with
    | nil => simp
    | cons v l ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  induction w generalizing l with
  | nil => simp [expand]
  | cons i w ih => rw [expand,ih,h,List.length_cons,pow_succ,mul_assoc]

/-- A Verma module retains an actual standard flag under any actual wall word,
with precisely the length computed by the doubling rule. -/
theorem word_vermaFlag_length (hd : DominantIntegral H Δ lam) (w : List Δ.support) (v : W) :
    ∃ F : VermaFiltration (M := ((word H Δ lam hd w).obj (orbitVerma H Δ lam v)).obj) H Δ,
      F.length = 2^w.length := by
  let X := orbitVerma H Δ lam v
  let Y := (word H Δ lam hd w).obj X
  let η := Center.dotAction H Δ v.val lam
  let I : VermaFiltration (M := X.obj) H Δ :=
    StandardFiltration.single η (LinearEquiv.refl (UniversalEnvelopingAlgebra K L) X.obj)
  obtain ⟨F⟩ := word_flag H Δ lam hd w X I
  have hX : objCharacter H Δ ((J).obj X) = listCharacter H Δ lam [v] := by
    simpa only [listCharacter,List.map_singleton,List.sum_singleton] using
      objCharacter_blockVerma H Δ χ η (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ v lam))
  have hY := word_listCharacter H Δ lam hd w X [v] hX
  have hF : objCharacter H Δ ((J).obj Y) = ∑ i : Fin F.length, vermaCharacterBasis H Δ (F.label i) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [vermaCharacterBasis_val]
    exact F.verma_character H Δ Y.property.1
  let e := (vermaCharacterBasis H Δ).constr ℤ (fun _ => (1:ℤ))
  have he (l : List W) : e (listCharacter H Δ lam l) = (l.length:ℤ) := by
    induction l with
    | nil => simp [listCharacter]
    | cons a l ih =>
      simp only [listCharacter,List.map_cons,List.sum_cons,map_add,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
      rw [show e (vermaCharacterBasis H Δ (Center.dotAction H Δ a.val lam)) = 1 from Basis.constr_basis _ _ _ _,ih,add_comm]
  have hcount : e (objCharacter H Δ ((J).obj Y)) = (F.length:ℤ) := by
    rw [hF,map_sum]
    simp only [e,Basis.constr_basis,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hlen := hcount.symm.trans ((congrArg e hY).trans (he _))
  rw [expand_length,List.length_singleton,mul_one] at hlen
  exact ⟨F,by exact_mod_cast hlen⟩

end BGG.TranslationWallWord
