import BGG.CategoryO.Projective
import BGG.CategoryO.FiniteLengthTheorem
import BGG.Verma.Indecomposable
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Artinian.Module

/-! Projective covers extracted from an actual projective presentation in O.
Fitting decomposition and descending chain termination supply essentiality. -/
noncomputable section
namespace BGG.FiniteLengthProjectiveCover
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

abbrev O := CategoryO.{u,u,u} K L H (nPos H Δ)
abbrev U := UniversalEnvelopingAlgebra K L

def subObj (P : O H Δ) (S : Submodule (U (K:=K) (L:=L)) P.obj) : O H Δ := by
  let : IsNoetherianRing (U (K:=K) (L:=L)) := enveloping_isNoetherianRing
  refine ⟨ModuleCat.of _ S, ?_⟩
  exact categoryOProperty_of_injective K L H (nPos H Δ)
    (ModuleCat.ofHom S.subtype) Subtype.val_injective P.property

def subInclusion (P : O H Δ) (S : Submodule (U (K:=K) (L:=L)) P.obj) :
    subObj H Δ P S ⟶ P := ObjectProperty.homMk (ModuleCat.ofHom S.subtype)

def retractOfProjection (P : O H Δ) (S : Submodule (U (K:=K) (L:=L)) P.obj)
    (r : P.obj →ₗ[U (K:=K) (L:=L)] S) (hr : r.comp S.subtype = LinearMap.id) :
    Retract (subObj H Δ P S) P where
  i := subInclusion H Δ P S
  r := ObjectProperty.homMk (ModuleCat.ofHom r)
  retract := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact hr

/-- Essentiality uses actual submodules and actual surjectivity, as in §3.9. -/
def IsEssential {P M : O H Δ} (q : P ⟶ M) : Prop :=
  ∀ T : Submodule (U (K:=K) (L:=L)) P.obj,
    Function.Surjective (q.hom.hom.comp T.subtype) → T = ⊤

/-- A projective cover, with no existence or projectivity field hidden in an axiom. -/
structure Cover (M : O H Δ) where
  P : O H Δ
  projective : Projective P
  q : P ⟶ M
  surjective : Function.Surjective q.hom
  essential : IsEssential H Δ q

/-- From any actual projective presentation, a minimal retract is an essential
projective presentation. This is the finite-length step in the existence of covers. -/
theorem exists_cover_of_presentation {P M : O H Δ} [Projective P]
    (q : P ⟶ M) (hq : Function.Surjective q.hom) :
    Nonempty (Cover H Δ M) := by
  classical
  letI scalarP : Module K P.obj :=
    Module.compHom P.obj (algebraMap K (U (K:=K) (L:=L)))
  letI towerP : IsScalarTower K (U (K:=K) (L:=L)) P.obj :=
    IsScalarTower.of_compHom K (U (K:=K) (L:=L)) P.obj
  letI commP : SMulCommClass (U (K:=K) (L:=L)) K P.obj :=
    ⟨fun a c m => by
      change a • (algebraMap K (U (K:=K) (L:=L)) c • m) =
        algebraMap K (U (K:=K) (L:=L)) c • (a • m)
      rw [smul_smul, smul_smul, Algebra.commutes c a]⟩
  have hOP : IsInCategoryO K L H (nPos H Δ) P.obj := P.property
  have hfinite := isFiniteLength_iff_isNoetherian_isArtinian.mp (hOP.isFiniteLength H Δ)
  letI := hfinite.1
  letI := hfinite.2
  let good (S : Submodule (U (K:=K) (L:=L)) P.obj) : Prop :=
    ∃ r : P.obj →ₗ[U (K:=K) (L:=L)] S,
      r.comp S.subtype = LinearMap.id ∧
      Function.Surjective (q.hom.hom.comp S.subtype)
  have hg : good ⊤ := by
    refine ⟨(Submodule.topEquiv).symm.toLinearMap, ?_, ?_⟩
    · ext x
      rfl
    · exact hq.comp Submodule.topEquiv.surjective
  obtain ⟨S, hS, hmin⟩ := WellFoundedLT.exists_minimal
    (inferInstance : WellFoundedLT (Submodule (U (K:=K) (L:=L)) P.obj))
    {S : Submodule (U (K:=K) (L:=L)) P.obj | good S} ⟨⊤, hg⟩
  obtain ⟨r, hr, hqS⟩ := hS
  let PS := subObj H Δ P S
  let qS : PS ⟶ M := subInclusion H Δ P S ≫ q
  letI : Projective PS := (retractOfProjection H Δ P S r hr).projective
  refine ⟨⟨PS, inferInstance, qS, hqS, ?_⟩⟩
  intro T hT
  let PT := subObj H Δ PS T
  let qT : PT ⟶ M := subInclusion H Δ PS T ≫ qS
  letI : Epi qT := (categoryO_epi_iff_surjective H (nPos H Δ) qT).mpr hT
  obtain ⟨a, ha⟩ := Projective.factors qS qT
  let f : Module.End (U (K:=K) (L:=L)) S := T.subtype.comp a.hom.hom
  have hqf : (q.hom.hom.comp S.subtype).comp f = q.hom.hom.comp S.subtype := by
    exact congrArg (fun b => b.hom.hom) ha
  have hqpow (n : ℕ) :
      (q.hom.hom.comp S.subtype).comp (f ^ n) = q.hom.hom.comp S.subtype := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ih, hqf]
  obtain ⟨n₀, hn⟩ := Filter.eventually_atTop.mp f.eventually_isCompl_ker_pow_range_pow
  let n := n₀ + 1
  let R := LinearMap.range (f ^ n)
  have hc : IsCompl R (LinearMap.ker (f ^ n)) := (hn n (Nat.le_succ n₀)).symm
  let inc : R →ₗ[U (K:=K) (L:=L)] P.obj := S.subtype.comp R.subtype
  let S' := LinearMap.range inc
  let e : R ≃ₗ[U (K:=K) (L:=L)] S' :=
    LinearEquiv.ofInjective inc (Subtype.val_injective.comp Subtype.val_injective)
  let r' : P.obj →ₗ[U (K:=K) (L:=L)] S' :=
    e.toLinearMap.comp ((R.projectionOnto (LinearMap.ker (f ^ n)) hc).comp r)
  have hr' : r'.comp S'.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    change e (R.projectionOnto (LinearMap.ker (f ^ n)) hc (r (S.subtype z.val))) = e z
    have hrv := LinearMap.congr_fun hr z.val
    change r (S.subtype z.val) = z.val at hrv
    rw [hrv, Submodule.projectionOnto_apply_left]
  have hsurj' : Function.Surjective (q.hom.hom.comp S'.subtype) := by
    intro m
    obtain ⟨x, hx⟩ := hqS m
    let z : R := ⟨(f ^ n) x, LinearMap.mem_range_self _ x⟩
    refine ⟨e z, ?_⟩
    change q.hom.hom ((f ^ n) x) = m
    exact (LinearMap.congr_fun (hqpow n) x).trans hx
  have hS' : good S' := ⟨r', hr', hsurj'⟩
  have hle : S' ≤ S := by
    rintro x ⟨y, rfl⟩
    exact y.val.property
  have heq : S = S' := le_antisymm (hmin hS' hle) hle
  have hRtop : R = ⊤ := by
    apply top_unique
    intro x _
    have hx : x.val ∈ S' := by rw [← heq]; exact x.property
    obtain ⟨y, hy⟩ := hx
    have hy' : y.val = x := Subtype.ext hy
    exact hy' ▸ y.property
  have hrangeT : LinearMap.range f ≤ T := by
    rintro x ⟨y, rfl⟩
    exact (a.hom.hom y).property
  apply top_unique
  intro x _
  have hx : x ∈ R := by rw [hRtop]; trivial
  have hpowrange : LinearMap.range (f ^ n) ≤ LinearMap.range f := by
    rintro y ⟨z, rfl⟩
    refine ⟨(f ^ n₀) z, ?_⟩
    change f ((f ^ n₀) z) = (f ^ (n₀ + 1)) z
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
  exact hrangeT (hpowrange hx)


theorem IsEssential.surjective_of_comp {P M X : O H Δ}
    {q : P ⟶ M} (hq : IsEssential H Δ q) (a : X ⟶ P)
    (ha : Function.Surjective (a ≫ q).hom) :
    Function.Surjective a.hom := by
  apply LinearMap.range_eq_top.mp
  apply hq (LinearMap.range a.hom.hom)
  intro m
  obtain ⟨x, hx⟩ := ha m
  exact ⟨⟨a.hom.hom x, LinearMap.mem_range_self _ x⟩, hx⟩

/-- Projective covers of the same actual O object are uniquely isomorphic over
that object. The proof uses projectivity and essentiality on both sides. -/
theorem Cover.unique {M : O H Δ} (C D : Cover H Δ M) :
    ∃ e : C.P ≅ D.P, e.hom ≫ D.q = C.q := by
  letI := C.projective
  letI := D.projective
  letI : Epi D.q := (categoryO_epi_iff_surjective H (nPos H Δ) D.q).mpr D.surjective
  obtain ⟨a, ha⟩ := Projective.factors C.q D.q
  have has : Function.Surjective a.hom := D.essential.surjective_of_comp H Δ a (ha ▸ C.surjective)
  letI : Epi a := (categoryO_epi_iff_surjective H (nPos H Δ) a).mpr has
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 D.P) a
  have hsq : s ≫ C.q = D.q := by
    rw [← ha, ← Category.assoc, hs, Category.id_comp]
  have hss : Function.Surjective s.hom :=
    C.essential.surjective_of_comp H Δ s (hsq ▸ D.surjective)
  have hai : Function.Injective a.hom := by
    intro x y hxy
    obtain ⟨x', rfl⟩ := hss x
    obtain ⟨y', rfl⟩ := hss y
    have hsa (z : D.P.obj) : a.hom.hom (s.hom.hom z) = z :=
      congrArg (fun b : D.P ⟶ D.P => b.hom.hom z) hs
    have h' : x' = y' := by simpa only [hsa] using hxy
    exact congrArg s.hom.hom h'
  letI : Mono a := (categoryO_mono_iff_injective H (nPos H Δ) a).mpr hai
  letI : IsIso a := isIso_of_mono_of_epi a
  exact ⟨asIso a, ha⟩

/-- Once enough projectives has been established independently, the construction
above gives essential projective covers of every object, rather than merely
choosing arbitrary projective presentations. -/
theorem exists_cover [EnoughProjectives (O H Δ)] (M : O H Δ) :
    Nonempty (Cover H Δ M) := by
  let P := Projective.over M
  exact exists_cover_of_presentation H Δ (Projective.π M)
    ((categoryO_epi_iff_surjective H (nPos H Δ) (Projective.π M)).mp inferInstance)

/-- Essentiality forbids any proper submodule from surjecting onto a simple head. -/
theorem Cover.proper_le_kernel {M : O H Δ} (C : Cover H Δ M)
    [IsSimpleModule (U (K:=K) (L:=L)) M.obj]
    (T : Submodule (U (K:=K) (L:=L)) C.P.obj) (hT : T ≠ ⊤) :
    T ≤ C.q.hom.hom.ker := by
  rcases eq_bot_or_eq_top (T.map C.q.hom.hom) with hz | ht
  · intro x hx
    have hy : C.q.hom.hom x ∈ T.map C.q.hom.hom :=
      Submodule.mem_map_of_mem hx
    rw [hz] at hy
    exact hy
  · exfalso
    apply hT
    apply C.essential T
    apply LinearMap.range_eq_top.mp
    simpa only [LinearMap.range_comp, Submodule.range_subtype] using ht

theorem Cover.kernel_isCoatom {M : O H Δ} (C : Cover H Δ M)
    [IsSimpleModule (U (K:=K) (L:=L)) M.obj] :
    IsCoatom C.q.hom.hom.ker := by
  let e := C.q.hom.hom.quotKerEquivOfSurjective C.surjective
  letI := IsSimpleModule.congr e
  exact isSimpleModule_iff_isCoatom.mp inferInstance

/-- A projective cover of a simple object has a unique maximal submodule. -/
theorem Cover.unique_maximal {M : O H Δ} (C : Cover H Δ M)
    [IsSimpleModule (U (K:=K) (L:=L)) M.obj] :
    ∃! T : Submodule (U (K:=K) (L:=L)) C.P.obj, IsCoatom T := by
  refine ⟨C.q.hom.hom.ker, C.kernel_isCoatom H Δ, ?_⟩
  intro T hT
  exact ((hT.le_iff_eq (C.kernel_isCoatom H Δ).ne_top).mp
    (C.proper_le_kernel H Δ T hT.ne_top)).symm

/-- The projective cover of a simple object is indecomposable as an actual module. -/
theorem Cover.indecomposable {M : O H Δ} (C : Cover H Δ M)
    [IsSimpleModule (U (K:=K) (L:=L)) M.obj] :
    BGG.ModuleIndecomposable (U (K:=K) (L:=L)) C.P.obj := by
  haveI := IsSimpleModule.nontrivial (U (K:=K) (L:=L)) M.obj
  obtain ⟨m, hm⟩ := exists_ne (0 : M.obj)
  obtain ⟨p, hp⟩ := C.surjective m
  have hp0 : p ≠ 0 := by
    intro h
    apply hm
    rw [← hp, h, map_zero]
  haveI : Nontrivial C.P.obj := ⟨⟨p, 0, hp0⟩⟩
  refine ⟨inferInstance, ?_⟩
  intro A B hAB
  by_cases hA : A = ⊤
  · exact Or.inr (eq_bot_of_top_isCompl (hA ▸ hAB))
  by_cases hB : B = ⊤
  · exact Or.inl (eq_bot_of_isCompl_top (hB ▸ hAB))
  exfalso
  apply (C.kernel_isCoatom H Δ).ne_top
  apply top_unique
  rw [← hAB.sup_eq_top]
  exact sup_le (C.proper_le_kernel H Δ A hA) (C.proper_le_kernel H Δ B hB)
end BGG.FiniteLengthProjectiveCover
