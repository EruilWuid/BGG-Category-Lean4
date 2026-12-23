import BGG.CategoryO.ProjectiveEnough
import BGG.CategoryO.FiniteLengthProjectiveCover
import BGG.CategoryO.NativeVermaExtensions

/-! Projective covers and classification of actual indecomposable projectives. -/
noncomputable section
namespace BGG.ProjectiveClassification
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
set_option allowUnsafeReducibility true
attribute [local reducible] NativeVermaExtensions.simpleObj
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
abbrev O := CategoryO.{u,u,u} K L H (nPos H Δ)
abbrev U := UniversalEnvelopingAlgebra K L
local instance scalarModule (M : ModuleCat.{u} (U (K:=K) (L:=L))) : Module K M :=
  Module.compHom M (algebraMap K (U (K:=K) (L:=L)))
local instance scalarTower (M : ModuleCat.{u} (U (K:=K) (L:=L))) :
    IsScalarTower K (U (K:=K) (L:=L)) M :=
  IsScalarTower.of_compHom K (U (K:=K) (L:=L)) M
local instance scalarComm (M : ModuleCat.{u} (U (K:=K) (L:=L))) :
    SMulCommClass (U (K:=K) (L:=L)) K M :=
  ⟨fun a c m => by
    change a • (algebraMap K (U (K:=K) (L:=L)) c • m) =
      algebraMap K (U (K:=K) (L:=L)) c • (a • m)
    rw [smul_smul, smul_smul, Algebra.commutes c a]⟩

local instance simpleObj_simple (μ : H →ₗ[K] K) :
    IsSimpleModule (U (K:=K) (L:=L)) (NativeVermaExtensions.simpleObj H Δ μ).obj :=
  Verma.simpleQuotient_isSimple H Δ μ

/-- Unconditional existence in the original category O. -/
theorem exists_cover (M : O H Δ) : Nonempty (FiniteLengthProjectiveCover.Cover H Δ M) := by
  letI := CategoryO.enoughProjectives H Δ
  exact FiniteLengthProjectiveCover.exists_cover H Δ M

/-- A chosen actual projective cover, justified by the construction above. -/
def cover (M : O H Δ) : FiniteLengthProjectiveCover.Cover H Δ M :=
  Classical.choice (exists_cover H Δ M)

def simpleCover (μ : H →ₗ[K] K) : FiniteLengthProjectiveCover.Cover H Δ
    (NativeVermaExtensions.simpleObj H Δ μ) :=
  cover H Δ (NativeVermaExtensions.simpleObj H Δ μ)

def P (μ : H →ₗ[K] K) : O H Δ := (simpleCover H Δ μ).P

theorem P_projective (μ : H →ₗ[K] K) : Projective (P H Δ μ) :=
  (simpleCover H Δ μ).projective

theorem P_indecomposable (μ : H →ₗ[K] K) :
    ModuleIndecomposable (U (K:=K) (L:=L)) (P H Δ μ).obj :=
  (simpleCover H Δ μ).indecomposable H Δ

/-- Fitting's lemma: an endomorphism preserving a nonzero quotient is invertible
on an indecomposable object of finite length. -/
theorem end_surjective_of_quotient {P M : O H Δ}
    (hind : ModuleIndecomposable (U (K:=K) (L:=L)) P.obj)
    (q : P ⟶ M) (hq : Function.Surjective q.hom) [Nontrivial M.obj]
    (f : Module.End (U (K:=K) (L:=L)) P.obj)
    (hf : q.hom.hom.comp f = q.hom.hom) : Function.Surjective f := by
  have hfinite := isFiniteLength_iff_isNoetherian_isArtinian.mp
    (P.property.isFiniteLength H Δ)
  letI := hfinite.1
  letI := hfinite.2
  have hpow (n : ℕ) : q.hom.hom.comp (f ^ n) = q.hom.hom := by
    induction n with
    | zero => ext x; rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hf, ih]
  obtain ⟨n₀, hn⟩ := Filter.eventually_atTop.mp f.eventually_isCompl_ker_pow_range_pow
  let n := n₀+1
  have hc := hn n (Nat.le_succ n₀)
  rcases hind.2 _ _ hc with hk | hr
  · have ht : LinearMap.range (f ^ n) = ⊤ := by
      simpa only [hk, bot_sup_eq] using hc.sup_eq_top
    have hs : Function.Surjective (f ^ n) := LinearMap.range_eq_top.mp ht
    intro x
    obtain ⟨y,hy⟩ := hs x
    refine ⟨(f ^ n₀) y, ?_⟩
    simpa only [n, pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply] using hy
  · obtain ⟨m,hm⟩ := exists_ne (0 : M.obj)
    obtain ⟨x,hx⟩ := hq m
    have hz : (f ^ n) x = 0 := by
      have hx' := LinearMap.mem_range_self (f ^ n) x
      rw [hr] at hx'
      exact hx'
    have he := LinearMap.congr_fun (hpow n) x
    change q.hom.hom ((f ^ n) x) = q.hom.hom x at he
    rw [hz, map_zero, hx] at he
    exact (hm he.symm).elim

/-- Every surjection from an indecomposable projective onto a nonzero object
is essential. This uses the actual module sublattice, not just a head label. -/
theorem essential_of_indecomposable {P M : O H Δ} [Projective P] [Nontrivial M.obj]
    (hind : ModuleIndecomposable (U (K:=K) (L:=L)) P.obj)
    (q : P ⟶ M) (hq : Function.Surjective q.hom) :
    FiniteLengthProjectiveCover.IsEssential H Δ q := by
  intro T hT
  let PT := FiniteLengthProjectiveCover.subObj H Δ P T
  let qT : PT ⟶ M := FiniteLengthProjectiveCover.subInclusion H Δ P T ≫ q
  letI : Epi qT := (categoryO_epi_iff_surjective H (nPos H Δ) qT).mpr hT
  obtain ⟨a,ha⟩ := Projective.factors q qT
  let f := T.subtype.comp a.hom.hom
  have hf : q.hom.hom.comp f = q.hom.hom := by
    exact congrArg (fun b : P ⟶ M => b.hom.hom) ha
  have hs := end_surjective_of_quotient H Δ hind q hq f hf
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := hs x
  exact (a.hom.hom y).property

/-- Every indecomposable projective is the projective cover of a unique
simple highest-weight object (existence of the weight). -/
theorem indecomposable_projective_iso {P : O H Δ} [Projective P]
    (hind : ModuleIndecomposable (U (K:=K) (L:=L)) P.obj) :
    ∃ μ : H →ₗ[K] K, Nonempty (P ≅ ProjectiveClassification.P H Δ μ) := by
  letI := hind.1
  have hfinite := isFiniteLength_iff_isNoetherian_isArtinian.mp
    (P.property.isFiniteLength H Δ)
  letI := hfinite.1
  letI : IsCoatomic (Submodule (U (K:=K) (L:=L)) P.obj) :=
    inferInstance
  obtain ⟨T,hT⟩ := IsCoatomic.exists_coatom (α:=Submodule (U (K:=K) (L:=L)) P.obj)
  letI : IsSimpleModule (U (K:=K) (L:=L)) (P.obj ⧸ T) := isSimpleModule_iff_isCoatom.mpr hT
  obtain ⟨μ,⟨e⟩⟩ := (P.property.quotient T).exists_simpleQuotient_equiv H Δ
  let q : P ⟶ NativeVermaExtensions.simpleObj H Δ μ :=
    ObjectProperty.homMk (ModuleCat.ofHom (e.toLinearMap.comp T.mkQ))
  have hq : Function.Surjective q.hom := e.surjective.comp T.mkQ_surjective
  letI := IsSimpleModule.nontrivial (U (K:=K) (L:=L))
    (NativeVermaExtensions.simpleObj H Δ μ).obj
  let C : FiniteLengthProjectiveCover.Cover H Δ (NativeVermaExtensions.simpleObj H Δ μ) :=
    ⟨P,inferInstance,q,hq,essential_of_indecomposable H Δ hind q hq⟩
  obtain ⟨a,ha⟩ := C.unique H Δ (simpleCover H Δ μ)
  exact ⟨μ,⟨a⟩⟩


/-- Different highest weights have nonisomorphic projective covers. -/
theorem P_iso_iff (μ ν : H →ₗ[K] K) :
    Nonempty (P H Δ μ ≅ P H Δ ν) ↔ μ = ν := by
  constructor
  · rintro ⟨a⟩
    let C := simpleCover H Δ μ
    let D := simpleCover H Δ ν
    let q : D.P ⟶ NativeVermaExtensions.simpleObj H Δ μ := a.inv ≫ C.q
    have hq : Function.Surjective q.hom := C.surjective.comp
      ((ModuleCat.epi_iff_surjective a.inv.hom).mp inferInstance)
    let e := q.hom.hom.quotKerEquivOfSurjective hq
    have hk : IsCoatom q.hom.hom.ker :=
      isSimpleModule_iff_isCoatom.mp (IsSimpleModule.congr e)
    obtain ⟨T,hT,huniq⟩ := D.unique_maximal H Δ
    have heq : q.hom.hom.ker = D.q.hom.hom.ker :=
      (huniq _ hk).trans (huniq _ (D.kernel_isCoatom H Δ)).symm
    let d := D.q.hom.hom.quotKerEquivOfSurjective D.surjective
    have hs : Nonempty (Verma.SimpleQuotient H Δ μ ≃ₗ[U (K:=K) (L:=L)]
        Verma.SimpleQuotient H Δ ν) := by
      dsimp only [e] at e
      rw [heq] at e
      exact ⟨e.symm.trans d⟩
    exact (Verma.simpleQuotient_equiv_iff H Δ μ ν).mp hs
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- Indecomposable projectives are classified by a unique highest weight. -/
theorem existsUnique_projective_weight {Q : O H Δ} [Projective Q]
    (hind : ModuleIndecomposable (U (K:=K) (L:=L)) Q.obj) :
    ∃! μ : H →ₗ[K] K, Nonempty (Q ≅ P H Δ μ) := by
  obtain ⟨μ,⟨e⟩⟩ := indecomposable_projective_iso H Δ hind
  refine ⟨μ,⟨e⟩,?_⟩
  rintro ν ⟨f⟩
  exact (P_iso_iff H Δ ν μ).mp ⟨f.symm ≪≫ e⟩

end BGG.ProjectiveClassification
