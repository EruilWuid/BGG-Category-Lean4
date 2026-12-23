import BGG.CategoryO.ProjectiveEnoughFlagged
import BGG.CategoryO.StandardFiltrationSummandRetract

/-! Every native projective object of category O has an actual Verma flag. -/
noncomputable section
namespace BGG.CategoryO
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- A native projective object is a retract of its constructed flagged presentation;
actual Verma flags descend through that module retract. -/
theorem projective_has_vermaFiltration
    (P : BGG.CategoryO.{u,u,u} K L H (nPos H Δ)) [Projective P] :
    Nonempty (VermaFiltration (M:=P.obj) H Δ) := by
  obtain ⟨p,⟨F⟩⟩ := projectivePresentation_with_filtration H Δ P
  obtain ⟨s,hs⟩ := Projective.factors (𝟙 P) p.f
  apply StandardFiltration.of_retract H Δ F p.p.property s.hom.hom p.f.hom.hom
  exact congrArg (fun t : P ⟶ P => t.hom.hom) hs
end BGG.CategoryO
