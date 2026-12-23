import BGG.Verma.WeakBGGCanonicalBiproduct
import BGG.Verma.HomDimension
import BGG.Weight.WeylLongestComplement
import BGG.Verma.DominantFinite

/-! The maximal submodule for a dominant integral highest weight, Humphreys §2.6. -/
noncomputable section
namespace BGG.Verma.DominantMaximal
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open WeakBGGCanonicalBiproduct Weight
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
attribute [local instance] WeakBGGRegularResolution.termSMul WeakBGGRegularResolution.termModule
  WeakBGGRegularResolution.termTower WeakBGGRegularResolution.termComm
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "C" => WeakBGGRegularResolution.Term H Δ lam
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
set_option Elab.async false

/-- Degree zero of the projected resolution is a single Verma module. -/
def zeroEquiv (h : DominantIntegral H Δ lam) : C 0 ≃ₗ[U] Space H Δ lam := by
  let w : Layer H Δ 0 := ⟨1,by rw [← weylLength_eq_rootWords_length,weylLength_one]⟩
  have hu (v : Layer H Δ 0) : v = w := by
    apply Subtype.ext
    exact (weylLength_eq_zero_iff H Δ _).mp ((weylLength_eq_rootWords_length H Δ _).trans v.property)
  let F := summand H Δ lam (n := 0)
  let e : term H Δ lam 0 ≅ F w :=
    { hom := biproduct.π F w
      inv := biproduct.ι F w
      hom_inv_id := by
        apply biproduct.hom_ext _ _
        intro v
        rw [hu v,Category.assoc,biproduct.ι_π_self,Category.comp_id,Category.id_comp]
      inv_hom_id := biproduct.ι_π_self F w }
  have hw : Center.dotAction H Δ w.val.val lam = lam := Center.dotAction_one H Δ lam
  let d : F w ≅ NativeVermaExtensions.vermaObj H Δ lam :=
    eqToIso (congrArg (NativeVermaExtensions.vermaObj H Δ) hw)
  exact ((categoryOInclusion K L H (nPos H Δ)).mapIso
    (splitIso H Δ lam h 0 ≪≫ e ≪≫ d)).toLinearEquiv

/-- The sum of the simple-reflection images in the original Verma module. -/
def reflectionSum (h : DominantIntegral H Δ lam) : Submodule U (Space H Δ lam) :=
  ⨆ i : Δ.support, (Center.reflectionVermaHom H Δ lam i (h i).choose (h i).choose_spec).range

include hlam in
theorem simple_range_le (i : Δ.support)
    (g : Space H Δ (Center.dotAction H Δ (weylSimple H Δ i).val lam) →ₗ[U] Space H Δ lam) :
    g.range ≤ reflectionSum H Δ lam hlam := by
  let n := (hlam i).choose
  have hn : lam ((generatorBasis H Δ).h' i) = (n : K) := (hlam i).choose_spec
  have hw : Center.dotAction H Δ (weylSimple H Δ i).val lam =
      lam - ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i := by
    rw [show Center.dotAction H Δ (weylSimple H Δ i).val lam = Center.simpleDotWeight H Δ i lam from
      Center.dotAction_simpleReflection H Δ i lam, Center.simpleDotWeight,hn,Nat.cast_succ]
  revert g
  rw [hw]
  intro g
  let f := Center.reflectionVermaHom H Δ lam i n hn
  have hf : f ≠ 0 := by
    intro he
    apply Center.lowerVector_ne_zero H Δ lam i (n+1)
    rw [← Center.reflectionVermaHom_generator H Δ lam i n hn]
    exact LinearMap.congr_fun he _
  obtain ⟨c,rfl⟩ := hom_eq_scalar_of_ne_zero H Δ _ lam f hf g
  refine le_trans ?_ (le_iSup (fun j : Δ.support =>
    (Center.reflectionVermaHom H Δ lam j (hlam j).choose (hlam j).choose_spec).range) i)
  rintro _ ⟨x,rfl⟩
  exact ⟨algebraMap K U c • x,by rw [map_smul,algebraMap_smul]; rfl⟩


include hlam in
theorem differential_range_le (d : C 1 →ₗ[U] Space H Δ lam) :
    d.range ≤ reflectionSum H Δ lam hlam := by
  let N := reflectionSum H Δ lam hlam
  let Q : CategoryO.{u,u,u} K L H (nPos H Δ) :=
    ⟨ModuleCat.of U (Space H Δ lam ⧸ N),
      CategoryODuality.property_of_membership H _ ((isInCategoryO H Δ lam).quotient N)⟩
  let b := splitIso H Δ lam hlam 1
  let d' : WeakBGGRegularSplitting.termObj H Δ lam hlam 1 ⟶ NativeVermaExtensions.vermaObj H Δ lam :=
    ObjectProperty.homMk (ModuleCat.ofHom d)
  let f : term H Δ lam 1 ⟶ NativeVermaExtensions.vermaObj H Δ lam :=
    b.inv ≫ d'
  let q : NativeVermaExtensions.vermaObj H Δ lam ⟶ Q :=
    ObjectProperty.homMk (ModuleCat.ofHom N.mkQ)
  have hz : f ≫ q = 0 := by
    apply biproduct.hom_ext' _ _
    intro w
    have hw : weylLength H Δ w.val = 1 :=
      (weylLength_eq_rootWords_length H Δ _).trans w.property
    obtain ⟨i,hi⟩ := (weylLength_eq_one_iff H Δ _).mp hw
    have hr : ∀ g : Space H Δ (Center.dotAction H Δ w.val.val lam) →ₗ[U] Space H Δ lam,
        g.range ≤ N := by
      rw [hi]
      exact simple_range_le H Δ lam hlam i
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero N).mpr
      (hr (biproduct.ι (summand H Δ lam) w ≫ f).hom.hom ⟨x,rfl⟩)
  have hz' : b.hom ≫ f ≫ q = 0 := by rw [hz,comp_zero]
  unfold f at hz'
  rw [Category.assoc,b.hom_inv_id_assoc] at hz'
  have hd : d' ≫ q = 0 := hz'
  rintro _ ⟨x,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero N).mp
    (LinearMap.congr_fun (congrArg (fun a => a.hom.hom) hd) x)

private theorem maximal_le_of_exact {X Y : Type u} [AddCommGroup X] [Module U X]
    [AddCommGroup Y] [Module U Y] (e : X ≃ₗ[U] Space H Δ lam)
    (d : Y →ₗ[U] X) (p : X →ₗ[U] SimpleQuotient H Δ lam)
    (hp : Function.Surjective p) (hex : Function.Exact d p)
    (N : Submodule U (Space H Δ lam)) (hd : (e.toLinearMap.comp d).range ≤ N) :
    maximalSubmodule H Δ lam ≤ N := by
  let q := p.comp e.symm.toLinearMap
  have hq : Function.Surjective q := hp.comp e.symm.surjective
  let := simpleQuotient_isSimple H Δ lam
  have hk : IsCoatom q.ker :=
    isSimpleModule_iff_isCoatom.mp (IsSimpleModule.congr (q.quotKerEquivOfSurjective hq))
  have he : maximalSubmodule H Δ lam = q.ker :=
    (existsUnique_maximal H Δ lam).unique (maximalSubmodule_isCoatom H Δ lam) hk
  rw [he]
  intro x hx
  obtain ⟨y,hy⟩ := (hex (e.symm x)).mp hx
  exact hd ⟨y,(congrArg e hy).trans (e.apply_symm_apply x)⟩

include hlam in
theorem maximalSubmodule_eq_reflectionSum :
    maximalSubmodule H Δ lam = reflectionSum H Δ lam hlam := by
  apply le_antisymm
  · exact maximal_le_of_exact H Δ lam (zeroEquiv H Δ lam hlam)
      (WeakBGGRegularResolution.differential H Δ lam 0)
      (WeakBGGRegularResolution.augmentation H Δ lam)
      (WeakBGGRegularResolution.augmentation_surjective H Δ lam hlam)
      (WeakBGGRegularResolution.exact_zero H Δ lam hlam) _ (differential_range_le H Δ lam hlam _)
  · apply iSup_le
    intro i
    let n := (hlam i).choose
    let ν := lam - ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i
    rintro _ ⟨x,rfl⟩
    obtain ⟨a,ha⟩ := RelationQuotient.exists_smul_generator
      (highestWeightRelations H (nPos H Δ) ν) x
    change a • generator H Δ ν = x at ha
    rw [← ha,map_smul]
    apply Submodule.smul_mem
    rw [Center.reflectionVermaHom_generator,Center.lowerVector_eq_pow_smul]
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (maximalSubmodule H Δ lam).mkQ (_ • generator H Δ lam) = 0
    rw [map_smul]
    exact simpleGenerator_lowering_relation H Δ lam i n (hlam i).choose_spec


/-- A single reflection image is cyclic, generated by the indicated power of the lowering operator. -/
theorem reflection_range_eq_span (i : Δ.support) (n : ℕ)
    (hn : lam ((generatorBasis H Δ).h' i) = (n : K)) :
    (Center.reflectionVermaHom H Δ lam i n hn).range =
      Submodule.span U {(UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).f i) ^ (n+1) •
        generator H Δ lam)} := by
  let ν := lam - ((n+1 : ℕ) : K) • (generatorBasis H Δ).baseSupp i
  rw [← Center.lowerVector_eq_pow_smul,← Center.reflectionVermaHom_generator H Δ lam i n hn]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨a,ha⟩ := RelationQuotient.exists_smul_generator
      (highestWeightRelations H (nPos H Δ) ν) x
    change a • generator H Δ ν = x at ha
    rw [← ha,map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_le]
    rintro _ rfl
    exact LinearMap.mem_range_self _ _

include hlam in
theorem maximalSubmodule_eq_lowering_spans :
    maximalSubmodule H Δ lam =
      ⨆ i : Δ.support, Submodule.span U
        {(UniversalEnvelopingAlgebra.ι K ((generatorBasis H Δ).f i) ^ ((hlam i).choose+1) •
          generator H Δ lam)} := by
  rw [maximalSubmodule_eq_reflectionSum H Δ lam hlam,reflectionSum]
  exact iSup_congr fun i => reflection_range_eq_span H Δ lam i _ (hlam i).choose_spec

end BGG.Verma.DominantMaximal