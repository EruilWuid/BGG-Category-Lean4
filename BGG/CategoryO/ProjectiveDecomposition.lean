import BGG.CategoryO.ProjectiveTwoStandardTerms
import BGG.CategoryO.ProjectiveCoverFlagConstraints
import Mathlib.LinearAlgebra.Pi

/-! Every projective is an actual finite sum of the indecomposable covers in §3.9. -/
set_option Elab.async false
noncomputable section
namespace BGG.ProjectiveClassification
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "hτ" => Chevalley.rootAntiInvolution_cartan H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
local notation "P₀" => P H Δ
local notation "S₀" => NativeVermaExtensions.simpleObj H Δ

theorem flag_length_add {X Y : CategoryO.{u,u,u} K L H (nPos H Δ)}
    (μ : Wt) (F : VermaFiltration (M := X.obj) H Δ)
    (G : VermaFiltration (M := Y.obj) H Δ)
    (he : vermaMultiplicity H Δ X.property =
      vermaMultiplicity H Δ (P₀ μ).property + vermaMultiplicity H Δ Y.property) :
    G.length < F.length := by
  obtain ⟨A⟩ := P_has_vermaFiltration H Δ μ
  obtain ⟨j,_,_⟩ := P_flag_existsUnique_self_label H Δ (τ) (hτ) μ A
  rw [F.vermaMultiplicity_eq_vector H Δ _,G.vermaMultiplicity_eq_vector H Δ _,
    A.vermaMultiplicity_eq_vector H Δ _] at he
  have ht := congrArg (Finsupp.linearCombination ℤ (fun _ : Wt => (1 : ℤ))) he
  rw [map_add,F.multiplicityVector_total,G.multiplicityVector_total,A.multiplicityVector_total] at ht
  have := j.isLt
  omega

/-- The index can be taken small. The finite product is the module direct sum. -/
theorem finite_cover_sum (X : CategoryO.{u,u,u} K L H (nPos H Δ)) [Projective X] :
    ∃ (I : Type) (_ : Fintype I) (a : I → Wt),
      Nonempty (X.obj ≃ₗ[U] ((i : I) → (P₀ (a i)).obj)) := by
  have aux (n : ℕ) (Y : CategoryO.{u,u,u} K L H (nPos H Δ)) [Projective Y]
      (F : VermaFiltration (M := Y.obj) H Δ) (hn : F.length = n) :
      ∃ (I : Type) (_ : Fintype I) (a : I → Wt),
        Nonempty (Y.obj ≃ₗ[U] ((i : I) → (P₀ (a i)).obj)) := by
    induction n using Nat.strong_induction_on generalizing Y with
    | h n ih =>
      rcases subsingleton_or_nontrivial Y.obj with hy|hy
      · let a : Empty → Wt := Empty.elim
        refine ⟨Empty,inferInstance,a,?_⟩
        let f : Y.obj →ₗ[U] ((i : Empty) → (P₀ (a i)).obj) := 0
        exact ⟨LinearEquiv.ofBijective f
          ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩⟩
      · obtain ⟨μ,q,hq⟩ := exists_nonzero_simple_quotient H Δ Y
        obtain ⟨Z,hz,⟨e⟩,he⟩ := split_cover_of_simple_quotient H Δ Y μ q hq
        let := hz
        obtain ⟨G⟩ := CategoryO.projective_has_vermaFiltration H Δ Z
        have hlt := flag_length_add H Δ μ F G he
        obtain ⟨I,t,a,⟨d⟩⟩ := ih G.length (hlt.trans_eq hn) Z G rfl
        let a' : Option I → Wt := fun i => i.elim μ a
        let E := LinearEquiv.piOptionEquivProd U (M := fun i : Option I => (P₀ (a' i)).obj)
        exact ⟨Option I,inferInstance,a',
          ⟨(e.trans ((LinearEquiv.refl U (P₀ μ).obj).prodCongr d)).trans E.symm⟩⟩
  obtain ⟨F⟩ := CategoryO.projective_has_vermaFiltration H Δ X
  exact aux F.length X F rfl

end BGG.ProjectiveClassification
