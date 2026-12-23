import BGG.CategoryO.CentralProjective
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Generator.Preadditive

/-! Finite sums of the actual projective covers generate an actual central-character category. -/
noncomputable section
namespace BGG.CategoryO
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open ZeroObject
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)

local instance centralBiproducts
    (η : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) :
    HasFiniteBiproducts (CentralCategory H Δ η) :=
  Abelian.hasFiniteBiproducts (C:=CentralCategory H Δ η)

/-- An explicitly finite iterated direct sum, with zero copies allowed. -/
def finiteCopies (G : CentralCategory H Δ χ) : ℕ → CentralCategory H Δ χ
  | 0 => 0
  | n+1 => finiteCopies G n ⊞ G

/-- A projective which detects every nonzero object presents each object by finitely many copies.
Noetherianity bounds the number of times a nonzero image must be adjoined. -/
theorem finiteCopies_surjects_of_detects (G : CentralCategory H Δ χ) [Projective G]
    (hdetect : ∀ Y : CentralCategory H Δ χ, Nontrivial Y.obj → ∃ g : G ⟶ Y, g ≠ 0)
    (M : CentralCategory H Δ χ) :
    ∃ n : ℕ, ∃ f : finiteCopies H Δ χ G n ⟶ M, Function.Surjective f.hom := by
  let A := UniversalEnvelopingAlgebra K L
  have hM : IsInCategoryO K L H (nPos H Δ) M.obj := M.property.1
  letI : Module.Finite A M.obj := hM.1
  letI : IsNoetherianRing A := enveloping_isNoetherianRing
  letI : WellFoundedGT (Submodule A M.obj) := IsNoetherian.wf inferInstance
  let good (S : Submodule A M.obj) : Prop :=
    ∃ n : ℕ, ∃ f : finiteCopies H Δ χ G n ⟶ M, S ≤ f.hom.hom.range
  have htop : good ⊤ := by
    refine WellFoundedGT.induction_top ⟨⊥, ?_⟩ ?_
    · exact ⟨0,0,bot_le⟩
    · rintro S hS ⟨n,f,hf⟩
      letI : Nontrivial (M.obj ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hS
      let Y : CentralCategory H Δ χ := ⟨ModuleCat.of A (M.obj ⧸ S),
        centralBlockProperty_quotient H Δ χ M.obj M.property S⟩
      let q : M ⟶ Y := ObjectProperty.homMk (ModuleCat.ofHom S.mkQ)
      have : Epi q := (centralCategory_epi_iff_surjective H Δ χ q).mpr S.mkQ_surjective
      obtain ⟨r,hr⟩ := hdetect Y inferInstance
      obtain ⟨g,hg⟩ := Projective.factors r q
      have hrpoint : ∃ p : G.obj, r.hom.hom p ≠ 0 := by
        by_contra! hz
        apply hr
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        exact LinearMap.ext hz
      obtain ⟨p,hp⟩ := hrpoint
      have hgp : S.mkQ (g.hom.hom p) = r.hom.hom p :=
        congrArg (fun t : G ⟶ Y => t.hom.hom p) hg
      let T := S ⊔ g.hom.hom.range
      have hST : S < T := by
        refine lt_of_le_of_ne le_sup_left ?_
        intro he
        have hpT : g.hom.hom p ∈ T := Submodule.mem_sup_right ⟨p,rfl⟩
        have hpS : g.hom.hom p ∈ S := he ▸ hpT
        exact hp (hgp.symm.trans ((Submodule.Quotient.mk_eq_zero S).mpr hpS))
      refine ⟨T,hST,n+1,biprod.desc f g,?_⟩
      apply sup_le
      · apply le_trans hf
        intro x hx
        obtain ⟨p,hp⟩ := hx
        refine ⟨(biprod.inl : finiteCopies H Δ χ G n ⟶ finiteCopies H Δ χ G (n+1)).hom p, ?_⟩
        have he := congrArg (fun t : finiteCopies H Δ χ G n ⟶ M => t.hom p)
          (biprod.inl_desc f g)
        exact he.trans hp
      · intro x hx
        obtain ⟨p,hp⟩ := hx
        refine ⟨(biprod.inr : G ⟶ finiteCopies H Δ χ G (n+1)).hom p, ?_⟩
        have he := congrArg (fun t : G ⟶ M => t.hom p) (biprod.inr_desc f g)
        exact he.trans hp
  obtain ⟨n,f,hf⟩ := htop
  exact ⟨n,f,LinearMap.range_eq_top.mp (top_unique hf)⟩

set_option allowUnsafeReducibility true
attribute [local reducible] finiteCopies

theorem finiteCopies_comp_eq_zero (P X Y : CentralCategory H Δ χ)
    (f : X ⟶ Y) (hf : ∀ t : P ⟶ X, t ≫ f = 0)
    (n : ℕ) (q : finiteCopies H Δ χ P n ⟶ X) : q ≫ f = 0 := by
  induction n with
  | zero => exact (isZero_zero (CentralCategory H Δ χ)).eq_of_src _ _
  | succ n ih =>
    apply biprod.hom_ext'
    · simpa only [← Category.assoc, comp_zero] using ih (biprod.inl ≫ q)
    · simpa only [← Category.assoc, comp_zero] using hf (biprod.inr ≫ q)

theorem isSeparator_of_finiteCopies_surjects (P : CentralCategory H Δ χ)
    (hfinite : ∀ X : CentralCategory H Δ χ, ∃ n : ℕ,
      ∃ q : finiteCopies H Δ χ P n ⟶ X, Function.Surjective q.hom) : IsSeparator P := by
  apply (Preadditive.isSeparator_iff P).mpr
  intro X Y f hf
  obtain ⟨n,q,hq⟩ := hfinite X
  letI : Epi q := (centralCategory_epi_iff_surjective H Δ χ q).mpr hq
  apply (cancel_epi q).mp
  simpa only [comp_zero] using finiteCopies_comp_eq_zero H Δ χ P X Y f hf n q

section Orbit
variable (μ : H →ₗ[K] K)
local instance : Finite (rootSystem H).Aut := Center.rootAutomorphism_finite (rootSystem H)
local instance : Fintype (rootSystem H).weylGroup := Fintype.ofFinite _

/-- The actual cover at each Weyl dot translate, in the fixed actual central category. -/
def centralOrbitProjective (w : (rootSystem H).weylGroup) :
    CentralCategory H Δ (Center.centralCharacter H Δ μ) :=
  centralProjective H Δ (Center.centralCharacter H Δ μ) (Center.dotAction H Δ w μ)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w μ))

/-- A finite sum of actual projective covers, with repetitions harmless. -/
def centralGenerator : CentralCategory H Δ (Center.centralCharacter H Δ μ) :=
  ⨁ centralOrbitProjective H Δ μ

attribute [local reducible] NativeVermaExtensions.simpleObj

instance centralOrbitProjective_projective (w : (rootSystem H).weylGroup) :
    Projective (centralOrbitProjective H Δ μ w) :=
  centralProjective_projective H Δ (Center.centralCharacter H Δ μ)
    (Center.dotAction H Δ w μ) (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w μ))

instance centralGenerator_projective : Projective (centralGenerator H Δ μ) := by
  change Projective (⨁ centralOrbitProjective H Δ μ)
  letI : ∀ w, Projective (centralOrbitProjective H Δ μ w) := centralOrbitProjective_projective H Δ μ
  infer_instance

/-- Every nonzero central object receives a nonzero map from an actual cover in its block. -/
theorem exists_centralProjective_nonzero_map
    (Y : CentralCategory H Δ χ) [Nontrivial Y.obj] :
    ∃ ν : H →ₗ[K] K, ∃ hν : Center.centralCharacter H Δ ν = χ,
      ∃ g : centralProjective H Δ χ ν hν ⟶ Y, g ≠ 0 := by
  let A := UniversalEnvelopingAlgebra K L
  have hY : IsInCategoryO K L H (nPos H Δ) Y.obj := Y.property.1
  have hfinite := isFiniteLength_iff_isNoetherian_isArtinian.mp (hY.isFiniteLength H Δ)
  letI := hfinite.1
  letI : IsCoatomic (Submodule A Y.obj) := inferInstance
  obtain ⟨T,hT⟩ := IsCoatomic.exists_coatom (α:=Submodule A Y.obj)
  letI : IsSimpleModule A (Y.obj ⧸ T) := isSimpleModule_iff_isCoatom.mpr hT
  letI : Nontrivial (Y.obj ⧸ T) := IsSimpleModule.nontrivial A _
  let Q : CentralCategory H Δ χ := ⟨ModuleCat.of A (Y.obj ⧸ T),
    centralBlockProperty_quotient H Δ χ Y.obj Y.property T⟩
  obtain ⟨ν,⟨e⟩⟩ := (hY.quotient T).exists_simpleQuotient_equiv H Δ
  have hν : Center.centralCharacter H Δ ν = χ :=
    scalar_character_eq_of_generalized χ (Center.centralCharacter H Δ ν)
      Q.property.2 (Center.central_smul_of_simpleQuotient_equiv H Δ ν e)
  let ee : Verma.SimpleQuotient H Δ ν ≃ₗ[A] Q.obj := e.symm
  let s : centralSimple H Δ χ ν hν ⟶ Q :=
    ObjectProperty.homMk (ModuleCat.ofHom ee.toLinearMap)
  letI : Epi s := (centralCategory_epi_iff_surjective H Δ χ s).mpr ee.surjective
  let r : centralProjective H Δ χ ν hν ⟶ Q :=
    centralCoverMap H Δ χ ν hν ≫ s
  letI : Epi r := inferInstance
  have hrs : Function.Surjective r.hom :=
    (centralCategory_epi_iff_surjective H Δ χ r).mp inferInstance
  let q : Y ⟶ Q := ObjectProperty.homMk (ModuleCat.ofHom T.mkQ)
  letI : Epi q := (centralCategory_epi_iff_surjective H Δ χ q).mpr T.mkQ_surjective
  obtain ⟨a,ha⟩ := Projective.factors r q
  have ha₀ : a ≠ 0 := by
    intro hz
    have hr : r = 0 := by rw [← ha,hz,zero_comp]
    obtain ⟨y,hy⟩ := exists_ne (0 : Q.obj)
    obtain ⟨x,hx⟩ := hrs y
    have hx₀ : r.hom x = 0 := by rw [hr]; rfl
    exact hy (hx.symm.trans hx₀)
  exact ⟨ν,hν,a,ha₀⟩

/-- The finite Weyl-orbit sum detects each actual nonzero block object. -/
theorem centralGenerator_detects
    (Y : CentralCategory H Δ (Center.centralCharacter H Δ μ)) [Nontrivial Y.obj] :
    ∃ g : centralGenerator H Δ μ ⟶ Y, g ≠ 0 := by
  obtain ⟨ν,hν,a,ha⟩ := exists_centralProjective_nonzero_map H Δ (Center.centralCharacter H Δ μ) Y
  obtain ⟨w,hw⟩ := (Center.centralCharacter_eq_iff_weylDotOrbit H Δ ν μ).mp hν
  subst ν
  let aw : centralOrbitProjective H Δ μ w ⟶ Y := a
  have ha' : aw ≠ 0 := ha
  refine ⟨biproduct.π (centralOrbitProjective H Δ μ) w ≫ aw, ?_⟩
  intro hz
  apply ha'
  apply (cancel_epi (biproduct.π (centralOrbitProjective H Δ μ) w)).mp
  dsimp only [centralGenerator] at hz
  rw [comp_zero]
  exact hz
/-- Every object is an actual quotient of finitely many copies of this actual generator. -/
theorem centralGenerator_finiteCopies_surjects
    (M : CentralCategory H Δ (Center.centralCharacter H Δ μ)) :
    ∃ n : ℕ, ∃ q : finiteCopies H Δ (Center.centralCharacter H Δ μ)
      (centralGenerator H Δ μ) n ⟶ M, Function.Surjective q.hom := by
  apply finiteCopies_surjects_of_detects H Δ (Center.centralCharacter H Δ μ)
  intro Y hY
  letI := hY
  exact centralGenerator_detects H Δ μ Y

theorem centralGenerator_isSeparator : IsSeparator (centralGenerator H Δ μ) :=
  isSeparator_of_finiteCopies_surjects H Δ (Center.centralCharacter H Δ μ)
    (centralGenerator H Δ μ) (centralGenerator_finiteCopies_surjects H Δ μ)

end Orbit

end BGG.CategoryO
