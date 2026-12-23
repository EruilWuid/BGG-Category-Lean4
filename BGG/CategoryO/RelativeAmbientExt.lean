import BGG.CategoryO.RelativeBorelInductionAdjunction
import BGG.CategoryO.RelativeBorelPreservesInjectives
import BGG.CategoryO.ExtRestrictionComparison
import BGG.CategoryO.ProjectiveEnoughInjectives
import BGG.CategoryO.StandardFiltrationHomSteps

/-! Comparing native category O Ext with ambient relative weight-category Ext. -/

noncomputable section

namespace BGG.CategoryO.RelativeAmbientExt

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open LieAlgebra.IsKilling BGG.Lie.RootTriangular RelativeBorel
open scoped ModuleCat.Algebra

universe u v w

section Generic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- Precomposition with a source isomorphism transfers vanishing of Ext. -/
theorem subsingleton_of_source_iso {A B X : C} (e : A ≅ B) (n : ℕ)
    (h : Subsingleton (Ext A X n)) : Subsingleton (Ext B X n) := by
  refine ⟨fun x y => ?_⟩
  have he : (Ext.mk₀ e.hom).comp x (zero_add n) = (Ext.mk₀ e.hom).comp y (zero_add n) := h.elim _ _
  have hh := congrArg (fun z : Ext A X n => (Ext.mk₀ e.inv).comp z (zero_add n)) he
  simpa only [Ext.mk₀_comp_mk₀_assoc,e.inv_hom_id,Ext.mk₀_id_comp] using hh

/-- Ext from a zero source vanishes in every degree. -/
theorem subsingleton_of_zero_source (A B : C) (hA : IsZero A) (n : ℕ) :
    Subsingleton (Ext A B n) := by
  apply subsingleton_of_forall_eq 0
  intro x
  calc
    x = (Ext.mk₀ (𝟙 A)).comp x (zero_add n) := (Ext.mk₀_id_comp x).symm
    _ = 0 := by rw [hA.eq_of_src (𝟙 A) 0,Ext.mk₀_zero,Ext.zero_comp]

/-- Vanishing in a fixed degree is preserved under extensions of sources. -/
theorem subsingleton_of_shortExact {S : ShortComplex C} (hS : S.ShortExact) (Y : C) (n : ℕ)
    (h₁ : Subsingleton (Ext S.X₁ Y n)) (h₃ : Subsingleton (Ext S.X₃ Y n)) :
    Subsingleton (Ext S.X₂ Y n) := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨y,rfl⟩ := Ext.contravariant_sequence_exact₂ hS Y x (h₁.elim _ 0)
  rw [h₃.elim y 0,Ext.comp_zero]

end Generic

section CategoryO

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "W" => RelativeWeightModules.Category K L H
local notation "Wᵇ" => RelativeWeightModules.Category K (bPos H Δ) (cartan H Δ)
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "J" => ambientFromO H Δ
local notation "V" μ => NativeVermaExtensions.vermaObj H Δ μ

attribute [local instance] ExtFinite.extFinite_enoughProjectives ExtFinite.extFinite_hasExt

local instance ambientHasExt : HasExt.{u+1} (RelativeWeightModules.Category.{u,u,u} K L H) :=
  HasExt.standard _

local instance borelHasExt :
    HasExt.{u+1} (RelativeWeightModules.Category.{u,u,u} K (bPos H Δ) (cartan H Δ)) :=
  HasExt.standard _

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

/-- The actual induced Borel weight line is the Verma as an ambient relative module. -/
def inducedLineIso (μ : H →ₗ[K] K) :
    (RelativeBorelInduction.induce H Δ).obj (line H Δ μ) ≅ (J).obj (V μ) := by
  letI := CharacterQuotient.characterModule (Verma.borelCharacter H Δ μ)
  letI := CharacterQuotient.characterScalarTower (Verma.borelCharacter H Δ μ)
  let e : lineModule H Δ μ ≃ₗ[UniversalEnvelopingAlgebra K (bPos H Δ)] K :=
    { toFun := lineScalars H Δ μ
      invFun := (lineScalars H Δ μ).symm
      left_inv := (lineScalars H Δ μ).left_inv
      right_inv := (lineScalars H Δ μ).right_inv
      map_add' := (lineScalars H Δ μ).map_add
      map_smul' := fun _ _ => rfl }
  let f := Induction.mapEquiv (PBW.envelopingMap (bPos H Δ).incl) e
  exact ObjectProperty.isoMk _ (f.trans (Verma.inducedBorelEquiv H Δ μ)).toModuleIso

/-- The first step of dimension shifting: actual Verma sources are acyclic against
the native injectives after inclusion into the ambient weight category. -/
theorem verma_acyclic (μ : H →ₗ[K] K) (I : O) [Injective I] (n : ℕ) :
    Subsingleton (Ext.{u+1} ((J).obj (V μ)) ((J).obj I) (n+1)) := by
  let Y := (J).obj I
  let B := line H Δ μ
  letI : Injective ((relativeRestriction H Δ).obj Y) := fromO_injective H Δ I
  let e := RelativeBorelInduction.extEquiv H Δ B Y (n+1)
  letI : Subsingleton (Ext.{u+1} B ((relativeRestriction H Δ).obj Y) (n+1)) :=
    Ext.subsingleton_of_injective B _ n
  exact subsingleton_of_source_iso (inducedLineIso H Δ μ) (n+1) (e.injective.subsingleton)

/-- A Verma flag passes ambient relative Ext-acyclicity to its actual filtered module. -/
theorem flagged_acyclic (M I : O) [Injective I] (F : VermaFiltration (M := M.obj) H Δ) (n : ℕ) :
    Subsingleton (Ext.{u+1} ((J).obj M) ((J).obj I) (n+1)) := by
  have hs (i : ℕ) (hi : i ≤ F.length) :
      Subsingleton (Ext.{u+1} ((J).obj (StandardFiltration.flagStepObj H Δ M F i)) ((J).obj I) (n+1)) := by
    induction i with
    | zero =>
      let Z := StandardFiltration.flagStepObj H Δ M F 0
      letI : Subsingleton (F.step 0) := by rw [F.zero]; infer_instance
      have hz : IsZero Z := by
        apply (IsZero.iff_id_eq_zero _).mpr
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        exact Subsingleton.elim _ _
      exact subsingleton_of_zero_source _ _ ((J).map_isZero hz) (n+1)
    | succ i ih =>
      let j : Fin F.length := ⟨i,by omega⟩
      let S := StandardFiltration.flagStepSequence H Δ M F j
      have hS : S.ShortExact := StandardFiltration.flagStepSequence_shortExact H Δ M F j
      exact subsingleton_of_shortExact (hS.map_of_exact (J)) ((J).obj I) (n+1)
        (ih (by omega)) (verma_acyclic H Δ (F.label j) I n)
  let last := StandardFiltration.flagStepObj H Δ M F F.length
  let e : last ≅ M := ObjectProperty.isoMk _
    ((LinearEquiv.ofTop (F.step F.length) F.exhaustive).toModuleIso)
  exact subsingleton_of_source_iso ((J).mapIso e) (n+1) (hs F.length le_rfl)

/-- A native morphism can be recovered from a map of the unchanged ambient modules. -/
def homLift {M N : O} (f : (J).obj M ⟶ (J).obj N) : M ⟶ N :=
  ObjectProperty.homMk f.hom

theorem map_homLift {M N : O} (f : (J).obj M ⟶ (J).obj N) :
    (J).map (homLift H Δ f) = f := rfl

/-- All native sources are acyclic against native injectives in the ambient relative category.
The first degree uses extension of maps into an injective and higher degrees use dimension shifting. -/
theorem injective_acyclic (M I : O) [Injective I] (n : ℕ) :
    Subsingleton (Ext.{u+1} ((J).obj M) ((J).obj I) (n+1)) := by
  induction n generalizing M with
  | zero =>
    obtain ⟨P,⟨F⟩⟩ := projectivePresentation_with_filtration H Δ M
    let S := ShortComplex.mk (kernel.ι P.f) P.f (kernel.condition P.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel P.f }
    let T := S.map (J)
    have hT : T.ShortExact := hS.map (J)
    have hp : Subsingleton (Ext.{u+1} T.X₂ ((J).obj I) 1) := flagged_acyclic H Δ P.p I F 0
    apply subsingleton_of_forall_eq 0
    intro a
    obtain ⟨b,rfl⟩ := Ext.contravariant_sequence_exact₃ hT ((J).obj I) a (hp.elim _ 0) (n₀ := 0) (by decide)
    obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective T.X₁ ((J).obj I)).surjective b
    let g := homLift H Δ f
    letI : Mono S.f := hS.mono_f
    obtain ⟨p,hp⟩ := Injective.factors g S.f
    have hpf : T.f ≫ (J).map p = f := by
      change (J).map S.f ≫ (J).map p = _
      rw [← Functor.map_comp,hp,map_homLift]
    have he : (Ext.mk₀ T.f).comp (Ext.mk₀ ((J).map p)) (zero_add 0) = Ext.mk₀ f := by
      rw [Ext.mk₀_comp_mk₀,hpf]
    rw [← he]
    exact hT.extClass_comp_assoc (Ext.mk₀ ((J).map p))
  | succ n ih =>
    obtain ⟨P,⟨F⟩⟩ := projectivePresentation_with_filtration H Δ M
    let S := ShortComplex.mk (kernel.ι P.f) P.f (kernel.condition P.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel P.f }
    let T := S.map (J)
    have hT : T.ShortExact := hS.map (J)
    have hp : Subsingleton (Ext.{u+1} T.X₂ ((J).obj I) (n+2)) := flagged_acyclic H Δ P.p I F (n+1)
    apply subsingleton_of_forall_eq 0
    intro a
    obtain ⟨b,rfl⟩ := Ext.contravariant_sequence_exact₃ hT ((J).obj I) a (hp.elim _ 0)
      (n₀ := n+1) (by omega)
    have hb : b = 0 := (ih S.X₁).elim b 0
    rw [hb,Ext.comp_zero]

/-- Inclusion identifies native Ext with Ext in the actual ambient Cartan-weight category. -/
def extEquiv (M N : O) (n : ℕ) :
    Ext.{u} M N n ≃ₗ[K] Ext.{u+1} ((J).obj M) ((J).obj N) n := by
  letI : EnoughInjectives O := CategoryO.enoughInjectives H Δ
  apply ExtRestrictionComparison.comparisonEquiv K (J) (𝟙 ((J).obj M)) _ _ n N
  · intro X
    constructor
    · intro f g h
      have h' : (J).map f = (J).map g := by simpa only [Category.id_comp] using h
      exact congrArg (homLift H Δ) h'
    · intro f
      refine ⟨homLift H Δ f,?_⟩
      change 𝟙 ((J).obj M) ≫ (J).map (homLift H Δ f) = f
      rw [Category.id_comp,map_homLift]
  · intro I hI i
    letI := hI
    exact injective_acyclic H Δ M I i

/-- The equivalence is the canonical map on extension classes induced by inclusion. -/
theorem extEquiv_apply {M N : O} (n : ℕ) (x : Ext.{u} M N n) :
    extEquiv H Δ M N n x = x.mapExactFunctor (J) := by
  change (Ext.mk₀ (𝟙 ((J).obj M))).comp (x.mapExactFunctor (J)) (zero_add n) = _
  exact Ext.mk₀_id_comp _

end CategoryO

end BGG.CategoryO.RelativeAmbientExt

