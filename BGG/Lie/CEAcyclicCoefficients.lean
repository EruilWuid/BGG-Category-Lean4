import BGG.Lie.CEFreeCohomology

/-! Positive-degree CE acyclicity is closed under extensions and direct summands of coefficients. -/

noncomputable section

namespace BGG.CEAcyclicCoefficients

open CEAugmentation CEFreeCochains CEFreeCohomology
open scoped TensorProduct

universe u

variable {K L A B C : Type u} [Field K] [LieRing L] [LieAlgebra K L] [NeZero (2 : K)]
  [AddCommGroup A] [Module K A] [Module (UniversalEnvelopingAlgebra K L) A]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) A] [SMulCommClass (UniversalEnvelopingAlgebra K L) K A]
  [AddCommGroup B] [Module K B] [Module (UniversalEnvelopingAlgebra K L) B]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) B] [SMulCommClass (UniversalEnvelopingAlgebra K L) K B]
  [AddCommGroup C] [Module K C] [Module (UniversalEnvelopingAlgebra K L) C]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) C] [SMulCommClass (UniversalEnvelopingAlgebra K L) K C]

local notation "U" => UniversalEnvelopingAlgebra K L

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The ordinary cochain extension commutes with postcomposition by a module morphism. -/
theorem extend_postcompose (q : A →ₗ[U] B) (n : ℕ) (f : (⋀[K]^n L) →ₗ[K] A) :
    extend ((q.restrictScalars K).comp f) = q.comp (extend f) := by
  apply LinearMap.restrictScalars_injective K
  apply TensorProduct.ext'
  intro a w
  change extend ((q.restrictScalars K).comp f) (a ⊗ₜ[K] w) = q (extend f (a ⊗ₜ[K] w))
  rw [extend_tmul,extend_tmul,q.map_smul]
  rfl

/-- The ordinary coboundary is natural in the coefficient module. -/
theorem coboundary_postcompose (q : A →ₗ[U] B) (n : ℕ) (f : (⋀[K]^n L) →ₗ[K] A) :
    coboundary n ((q.restrictScalars K).comp f) =
      (q.restrictScalars K).comp (coboundary n f) := by
  apply (cochainEquiv (K := K) (L := L) (M := B) (n+1)).symm.injective
  change extend (differential n ((q.restrictScalars K).comp f)) =
    extend ((q.restrictScalars K).comp (differential n f))
  rw [extend_differential,extend_postcompose,extend_postcompose,extend_differential,LinearMap.comp_assoc]

/-- Every positive-degree closed cochain in the coefficient module is a boundary. -/
def PositiveAcyclic (M : Type u) [AddCommGroup M] [Module K M]
    [Module U M] [IsScalarTower K U M] [SMulCommClass U K M] : Prop :=
  ∀ (n : ℕ) (f : (⋀[K]^(n+1) L) →ₗ[K] M), coboundary (n+1) f = 0 →
    ∃ g : (⋀[K]^n L) →ₗ[K] M, coboundary n g = f

/-- In positive degrees an acyclic coefficient module has a zero cohomology quotient. -/
theorem cohomology_subsingleton (ha : PositiveAcyclic (K := K) (L := L) A) (n : ℕ) :
    Subsingleton (Cohomology (K := K) (L := L) (M := A) (n+1)) := by
  let Z := cocycles (K := K) (L := L) (M := A) (n+1)
  let B := boundaries (K := K) (L := L) (M := A) (n+1)
  have hb : B = ⊤ := by
    apply top_unique
    intro f _
    obtain ⟨g,hg⟩ := ha n f.val f.property
    exact ⟨g,Subtype.ext hg⟩
  exact (Submodule.Quotient.subsingleton_iff (p := B)).mpr hb

/-- In a short exact coefficient sequence with acyclic ends, the middle is acyclic. -/
theorem of_short_exact (i : A →ₗ[U] B) (q : B →ₗ[U] C)
    (hi : Function.Injective i) (hq : Function.Surjective q) (he : Function.Exact i q)
    (ha : PositiveAcyclic (K := K) (L := L) A) (hc : PositiveAcyclic (K := K) (L := L) C) :
    PositiveAcyclic (K := K) (L := L) B := by
  intro n f hf
  let j := i.restrictScalars K
  let p := q.restrictScalars K
  have hcf : coboundary (n+1) (p.comp f) = 0 := by
    rw [coboundary_postcompose q (n+1) f,hf,LinearMap.comp_zero]
  obtain ⟨gC,hgC⟩ := hc n (p.comp f) hcf
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  let gB := s.comp gC
  have hqg : p.comp gB = gC := by
    dsimp only [gB]
    rw [← LinearMap.comp_assoc,hs,LinearMap.id_comp]
  let fB := f - coboundary n gB
  have hqf : p.comp fB = 0 := by
    dsimp only [fB]
    rw [LinearMap.comp_sub,← coboundary_postcompose q n gB,hqg,hgC,sub_self]
  let e := LinearEquiv.ofInjective j hi
  let fR := fB.codRestrict j.range (fun v => by
    have hv : q (fB v) = 0 := LinearMap.congr_fun hqf v
    exact (he (fB v)).mp hv)
  let fA := e.symm.toLinearMap.comp fR
  have hif : j.comp fA = fB := by
    apply LinearMap.ext
    intro v
    exact congrArg Subtype.val (e.apply_symm_apply (fR v))
  have hAf : coboundary (n+1) fA = 0 := by
    apply LinearMap.ext
    intro v
    apply hi
    have h : j.comp (coboundary (n+1) fA) = 0 := by
      rw [← coboundary_postcompose i (n+1) fA,hif]
      dsimp only [fB]
      rw [map_sub,hf,show coboundary (n+1) (coboundary n gB) = 0 from
        differential_squared n gB,sub_zero]
    exact (LinearMap.congr_fun h v).trans (map_zero i).symm
  obtain ⟨gA,hgA⟩ := ha n fA hAf
  refine ⟨gB+j.comp gA,?_⟩
  rw [map_add,coboundary_postcompose i n gA,hgA,hif]
  dsimp only [fB]
  abel

/-- A retract of an acyclic coefficient module is acyclic. -/
theorem of_retract (i : A →ₗ[U] B) (p : B →ₗ[U] A) (h : p.comp i = LinearMap.id)
    (hb : PositiveAcyclic (K := K) (L := L) B) :
    PositiveAcyclic (K := K) (L := L) A := by
  intro n f hf
  have hclosed : coboundary (n+1) ((i.restrictScalars K).comp f) = 0 := by
    rw [coboundary_postcompose i (n+1) f,hf,LinearMap.comp_zero]
  obtain ⟨g,hg⟩ := hb n ((i.restrictScalars K).comp f) hclosed
  refine ⟨(p.restrictScalars K).comp g,?_⟩
  rw [coboundary_postcompose p n g,hg,← LinearMap.comp_assoc]
  change (((p.comp i).restrictScalars K).comp f) = f
  rw [h]
  rfl

end BGG.CEAcyclicCoefficients