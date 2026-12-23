import BGG.CategoryO.DominantWallWord
import BGG.Examples.Sl3.WallWordProjectives

/-! Both reduced words in §7.16 kill the dominant simple. The eight-term
projective example uses the dominant Verma module. -/
set_option Elab.async false
noncomputable section
namespace BGG.Examples.Sl3
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO TranslationVermaFiltration TranslationIntegralEquivalence ProjectiveClassification
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "Δ" => standardBase
local notation "Wt" => cartan →ₗ[ℂ] ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ Algebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096
variable (lam : cartan →ₗ[ℂ] ℂ) (hd : DominantIntegral cartan standardBase lam) (i : Fin 2)
local notation "T" => TranslationWallWord.word cartan Δ lam hd (List.map simpleIndex [i,1-i,i])

theorem dominantSimple_wallWord_zero :
    IsZero ((T).obj (orbitSimple cartan Δ lam (weylElement 0))) :=
  TranslationWallWord.word_kills_dominant cartan Δ lam hd ([i,1-i,i].map simpleIndex)
    (by simp)

theorem dominantSimple_flag_length (F : VermaFiltration
    (M:=((T).obj (orbitSimple cartan Δ lam (weylElement 0))).obj) cartan Δ) :
    F.length = 0 := by
  let X := (T).obj (orbitSimple cartan Δ lam (weylElement 0))
  have he := congrArg (fun f => f.hom.hom)
    ((IsZero.iff_id_eq_zero X).mp (dominantSimple_wallWord_zero lam hd i))
  let : Subsingleton X.obj := subsingleton_of_forall_eq 0 (fun x => DFunLike.congr_fun he x)
  by_contra hn
  let j : Fin F.length := ⟨0,Nat.pos_of_ne_zero hn⟩
  let A := (F.step j.val).comap (F.step (j.val+1)).subtype
  have hs : Subsingleton (F.step (j.val+1)) :=
    (F.step (j.val+1)).subtype_injective.subsingleton
  have hq : Subsingleton ((F.step (j.val+1)) ⧸ A) := A.mkQ_surjective.subsingleton
  have hz : Subsingleton (Verma.Space cartan Δ (F.label j)) := (F.factor j).surjective.subsingleton
  exact Verma.generator_ne_zero cartan Δ (F.label j) (hz.elim _ _)

theorem wall_word_comparison :
    IsZero ((T).obj (orbitSimple cartan Δ lam (weylElement 0))) ∧
    (∃ F : VermaFiltration (M:=((T).obj (orbitSimple cartan Δ lam (weylElement 5))).obj)
      cartan Δ, F.length = 8) ∧
    (∃ F : VermaFiltration (M:=((T).obj (orbitVerma cartan Δ lam (weylElement 0))).obj)
      cartan Δ, F.length = 8) ∧
    Nonempty ((dominantWallWordObject lam hd i).obj ≃ₗ[U]
      ((P cartan Δ (orbitWeight lam 5)).obj × (P cartan Δ (orbitWeight lam (firstWallIndex i))).obj)) :=
  ⟨dominantSimple_wallWord_zero lam hd i,two_wall_words_antidominantSimple_flags lam hd i,
    two_wall_words_vermaFlags lam hd 0 i,dominantWallWord_projective_sum lam hd i⟩

end BGG.Examples.Sl3
