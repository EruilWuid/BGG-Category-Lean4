import BGG.CategoryO.JointFiberLinkage
import BGG.CategoryO.ExtYoneda
import BGG.CategoryO.VermaHigherExtBounds

/-! Native first extensions across different joint fibers vanish. -/
noncomputable section
namespace BGG.JointFiberExtVanishing
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits LieAlgebra.IsKilling
open BGG.CategoryO BGG.Lie.RootTriangular
open scoped Classical ModuleCat.Algebra
set_option maxHeartbeats 2400000

private theorem indecomposable_of_nonsplit_simple_extension {R M A B : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [IsSimpleModule R A] [IsSimpleModule R B] (i : A →ₗ[R] M) (p : M →ₗ[R] B)
    (hi : Function.Injective i) (hp : Function.Surjective p) (he : Function.Exact i p)
    (hn : ¬ ∃ s : B →ₗ[R] M, p.comp s = LinearMap.id) : ModuleIndecomposable R M := by
  letI : Nontrivial B := IsSimpleModule.nontrivial R B
  let e := LinearEquiv.ofInjective i hi
  have ha : IsAtom i.range := isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr e.symm)
  have hker : p.ker = i.range := LinearMap.exact_iff.mp he
  refine ⟨hp.nontrivial, ?_⟩
  intro P Q hPQ
  have force (T : Submodule R M) (hT : T ≠ ⊥) : i.range ≤ T := by
    by_contra ht
    have hd : T ⊓ i.range = ⊥ := by
      by_contra hne
      have heq := (ha.le_iff_eq hne).mp (inf_le_right : T ⊓ i.range ≤ i.range)
      exact ht (heq ▸ inf_le_left)
    let f := p.comp T.subtype
    have hf : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · intro hx
        have hr : x.val ∈ i.range := hker ▸ (show x.val ∈ p.ker from hx)
        have hh : x.val ∈ T ⊓ i.range := ⟨x.property,hr⟩
        rw [hd,Submodule.mem_bot] at hh
        exact Subtype.ext hh
      · rintro rfl
        exact map_zero f
    letI : Nontrivial T := T.nontrivial_iff_ne_bot.mpr hT
    have hf0 : f ≠ 0 := by
      intro h
      obtain ⟨x,hx⟩ := exists_ne (0 : T)
      apply hx
      apply hf
      simp [h]
    let u := LinearEquiv.ofBijective f ⟨hf,LinearMap.surjective_of_ne_zero hf0⟩
    apply hn
    refine ⟨T.subtype.comp u.symm.toLinearMap,?_⟩
    ext x
    exact u.apply_symm_apply x
  by_contra! hnz
  have him := le_inf (force P hnz.1) (force Q hnz.2)
  rw [hPQ.inf_eq_bot] at him
  exact ha.ne_bot (le_bot_iff.mp him)

universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
attribute [local instance] VermaHigherExtBounds.linkage_enoughProjectives VermaHigherExtBounds.linkage_hasExt

/-- Two simple objects with distinct joint fiber labels have no first extensions in either order. -/
theorem extOne_subsingleton (μ ν : H →ₗ[K] K)
    (hne : ¬ (Center.centralCharacter H Δ μ = Center.centralCharacter H Δ ν ∧
      rootCosetOf H μ = rootCosetOf H ν)) :
    Subsingleton (Ext (NativeVermaExtensions.simpleObj H Δ μ)
      (NativeVermaExtensions.simpleObj H Δ ν) 1) := by
  apply ext1_subsingleton_of_split_extensions
  intro S hS e₁ e₃
  let i : Verma.SimpleQuotient H Δ ν →ₗ[U] S.X₂.obj := S.f.hom.hom.comp e₁.hom.hom.hom
  let p : S.X₂.obj →ₗ[U] Verma.SimpleQuotient H Δ μ := e₃.hom.hom.hom.comp S.g.hom.hom
  have hi₁ : Function.Injective e₁.hom.hom.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hs₁ : Function.Surjective e₁.hom.hom.hom := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hi₃ : Function.Injective e₃.hom.hom.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hs₃ : Function.Surjective e₃.hom.hom.hom := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hi : Function.Injective i := ((categoryO_mono_iff_injective H (nPos H Δ) S.f).mp hS.mono_f).comp hi₁
  have hp : Function.Surjective p := hs₃.comp ((categoryO_epi_iff_surjective H (nPos H Δ) S.g).mp hS.epi_g)
  have he : Function.Exact i p := (Function.Injective.comp_exact_iff_exact hi₃).2
    ((Function.Surjective.comp_exact_iff_exact hs₁).2 (NativeVermaExtensions.shortExact_function_exact H Δ hS))
  by_contra hn
  have hn' : ¬ ∃ s : Verma.SimpleQuotient H Δ μ →ₗ[U] S.X₂.obj, p.comp s = LinearMap.id := by
    rintro ⟨s,hs⟩
    let sec : S.X₃ ⟶ S.X₂ := ObjectProperty.homMk (ModuleCat.ofHom (s.comp e₃.hom.hom.hom))
    apply hn
    apply (extClass_eq_zero_iff_splitting hS).mp
    apply extClass_eq_zero_of_section hS sec
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    ext x
    apply hi₃
    exact DFunLike.congr_fun hs (e₃.hom.hom.hom x)
  letI : IsSimpleModule U (Verma.SimpleQuotient H Δ ν) := Verma.simpleQuotient_isSimple H Δ ν
  letI : IsSimpleModule U (Verma.SimpleQuotient H Δ μ) := Verma.simpleQuotient_isSimple H Δ μ
  have hind := indecomposable_of_nonsplit_simple_extension i p hi hp he hn'
  have hμ : OccursAsSubquotient U (Verma.SimpleQuotient H Δ μ) S.X₂.obj :=
    ⟨⊤, p.comp Submodule.topEquiv.toLinearMap, hp.comp Submodule.topEquiv.surjective⟩
  let e := LinearEquiv.ofInjective i hi
  have hν : OccursAsSubquotient U (Verma.SimpleQuotient H Δ ν) S.X₂.obj :=
    ⟨i.range, e.symm.toLinearMap, e.symm.surjective⟩
  have hO : IsInCategoryO K L H (nPos H Δ) S.X₂.obj := S.X₂.property
  exact hne ((indecomposableLinkage_iff_central_and_coset H Δ μ ν).mp
    (IndecomposableLinkage.witness hO hind hμ hν))

end BGG.JointFiberExtVanishing
