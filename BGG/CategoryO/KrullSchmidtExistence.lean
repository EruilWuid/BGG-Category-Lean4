import BGG.CategoryO.KrullSchmidtCorner
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Pi

/-! Artinian modules split into finite direct sums of indecomposable modules. -/
set_option Elab.async false
noncomputable section
namespace BGG.KrullSchmidt
open Module
open scoped Classical
universe u v
variable {R : Type u} [Ring R]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable (R)

def Decomposes (A : Type v) [AddCommGroup A] [Module R A] : Prop :=
  ∃ (I : Type) (_ : Fintype I) (P : I → ModuleCat.{v} R),
    (∀ i, ModuleIndecomposable R (P i)) ∧ Nonempty (A ≃ₗ[R] (∀ i, ↥(P i)))

variable {R} {A B : Type v} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]

theorem Decomposes.of_equiv (e : A ≃ₗ[R] B) (h : Decomposes R B) :
    Decomposes R A := by
  obtain ⟨I,ht,P,hp,⟨a⟩⟩ := h
  exact ⟨I,ht,P,hp,⟨e.trans a⟩⟩

theorem Decomposes.zero [Subsingleton A] : Decomposes R A := by
  let P := fun _ : Empty => ModuleCat.of R A
  refine ⟨Empty,inferInstance,P,(fun i => nomatch i),⟨LinearEquiv.ofBijective 0 ?_⟩⟩
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩

theorem Decomposes.single (h : ModuleIndecomposable R A) : Decomposes R A :=
  ⟨Unit,inferInstance,fun _ => ModuleCat.of R A, fun _ => h,
    ⟨(LinearEquiv.funUnique Unit R A).symm⟩⟩

theorem Decomposes.prod (ha : Decomposes R A) (hb : Decomposes R B) :
    Decomposes R (A × B) := by
  obtain ⟨I,hi,P,hp,⟨a⟩⟩ := ha
  obtain ⟨J,hj,Q,hq,⟨b⟩⟩ := hb
  let F : I ⊕ J → ModuleCat.{v} R := Sum.elim P Q
  refine ⟨I ⊕ J,inferInstance,F,?_,?_⟩
  · rintro (i|j)
    · exact hp i
    · exact hq j
  · exact ⟨(a.prodCongr b).trans (LinearEquiv.sumPiEquivProdPi R I J
      (fun i => ↥(F i))).symm⟩

theorem smaller (S : Submodule R A) (P Q : Submodule R S)
    (hc : IsCompl P Q) (hQ : Q ≠ ⊥) : P.map S.subtype < S := by
  have hp : P ≠ ⊤ := by
    intro ht
    exact hQ (eq_bot_of_top_isCompl (ht ▸ hc))
  have h := Submodule.map_strictMono_of_injective S.subtype_injective (lt_top_iff_ne_top.mpr hp)
  simpa only [Submodule.map_top,Submodule.range_subtype] using h

theorem decomposes [IsArtinian R A] : Decomposes R A := by
  have aux (S : Submodule R A) : Decomposes R S := by
    induction S using WellFoundedLT.induction with
    | ind S ih =>
      rcases subsingleton_or_nontrivial S with hs|hs
      · exact Decomposes.zero
      by_cases h : ModuleIndecomposable R S
      · exact Decomposes.single h
      rw [ModuleIndecomposable, and_iff_right hs] at h
      push Not at h
      obtain ⟨P,Q,hc,hP,hQ⟩ := h
      have hp := Decomposes.of_equiv (Submodule.equivMapOfInjective S.subtype S.subtype_injective P)
        (ih _ (smaller S P Q hc hQ))
      have hq := Decomposes.of_equiv (Submodule.equivMapOfInjective S.subtype S.subtype_injective Q)
        (ih _ (smaller S Q P hc.symm hP))
      exact Decomposes.of_equiv (Submodule.prodEquivOfIsCompl P Q hc).symm (hp.prod hq)
  exact Decomposes.of_equiv (LinearEquiv.ofTop (⊤ : Submodule R A) rfl).symm (aux ⊤)

end BGG.KrullSchmidt
