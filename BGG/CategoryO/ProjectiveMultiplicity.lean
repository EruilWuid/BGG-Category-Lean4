import BGG.CategoryO.ProjectiveHom
import BGG.CategoryO.Multiplicity

/-! Projective Hom dimensions compute composition multiplicities, by exact additivity. -/
noncomputable section
namespace BGG.ProjectiveMultiplicity
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
abbrev O := CategoryO.{u,u,u} K L H (nPos H Δ)
abbrev U := UniversalEnvelopingAlgebra K L
variable {M : Type u} [AddCommGroup M] [Module K M] [Module (U (K:=K) (L:=L)) M]
  [IsScalarTower K (U (K:=K) (L:=L)) M] [SMulCommClass (U (K:=K) (L:=L)) K M]

@[reducible] def obj (hM : IsInCategoryO K L H (nPos H Δ) M) : O H Δ :=
  ⟨ModuleCat.of (U (K:=K) (L:=L)) M, CategoryODuality.property_of_membership H (nPos H Δ) hM⟩

/-- Native morphisms agree linearly with the actual enveloping-linear maps. -/
def rawHomEquiv (P : O H Δ) (hM : IsInCategoryO K L H (nPos H Δ) M) :
    (P ⟶ obj H Δ hM) ≃ₗ[K] (P.obj →ₗ[U (K:=K) (L:=L)] M) where
  toFun f := f.hom.hom
  invFun f := ObjectProperty.homMk (ModuleCat.ofHom f)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c f := by
    ext x
    change (algebraMap K (U (K:=K) (L:=L)) c) • f.hom.hom x = c • f.hom.hom x
    exact algebraMap_smul (U (K:=K) (L:=L)) c (f.hom.hom x)

/-- Projectivity makes Hom dimensions additive on the actual submodule quotient sequence. -/
theorem finrank_rawHom_add_submodule (μ : H →ₗ[K] K)
    (hM : IsInCategoryO K L H (nPos H Δ) M) (Q : Submodule (U (K:=K) (L:=L)) M) :
    Module.finrank K ((ProjectiveClassification.P H Δ μ).obj →ₗ[U (K:=K) (L:=L)] M) =
      Module.finrank K ((ProjectiveClassification.P H Δ μ).obj →ₗ[U (K:=K) (L:=L)] Q) +
      Module.finrank K ((ProjectiveClassification.P H Δ μ).obj →ₗ[U (K:=K) (L:=L)] (M ⧸ Q)) := by
  let P := ProjectiveClassification.P H Δ μ
  letI := ProjectiveClassification.P_projective H Δ μ
  letI := IsInCategoryO.hom_finite H Δ P.property hM
  let f : (P.obj →ₗ[U (K:=K) (L:=L)] Q) →ₗ[K] (P.obj →ₗ[U (K:=K) (L:=L)] M) := {
    toFun := fun a => Q.subtype.comp a
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let q : (P.obj →ₗ[U (K:=K) (L:=L)] M) →ₗ[K] (P.obj →ₗ[U (K:=K) (L:=L)] (M ⧸ Q)) := {
    toFun := fun a => Q.mkQ.comp a
    map_add' := fun a b => by ext x; exact Q.mkQ.map_add (a x) (b x)
    map_smul' := fun c a => by ext x; exact (Q.mkQ.restrictScalars K).map_smul c (a x) }
  have hf : Function.Injective f := by
    intro a b hab
    ext x
    exact LinearMap.congr_fun hab x
  have hq : Function.Surjective q := by
    intro a
    let q' : obj H Δ hM ⟶ obj H Δ (hM.quotient Q) := ObjectProperty.homMk (ModuleCat.ofHom Q.mkQ)
    letI : Epi q' := (categoryO_epi_iff_surjective H (nPos H Δ) q').mpr Q.mkQ_surjective
    let a' : P ⟶ obj H Δ (hM.quotient Q) := ObjectProperty.homMk (ModuleCat.ofHom a)
    obtain ⟨b,hb⟩ := Projective.factors a' q'
    exact ⟨b.hom.hom,congrArg (fun t : P ⟶ obj H Δ (hM.quotient Q) => t.hom.hom) hb⟩
  have hk : q.ker = f.range := by
    ext a
    constructor
    · intro ha
      have ham (x : P.obj) : a x ∈ Q :=
        (Submodule.Quotient.mk_eq_zero Q).mp (LinearMap.congr_fun ha x)
      exact ⟨a.codRestrict Q ham,rfl⟩
    · rintro ⟨b,rfl⟩
      ext x
      exact (Submodule.Quotient.mk_eq_zero Q).mpr (b x).property
  have hr : Module.finrank K q.range = Module.finrank K (P.obj →ₗ[U (K:=K) (L:=L)] (M ⧸ Q)) :=
    (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hq)).finrank_eq
  have hn : Module.finrank K q.ker = Module.finrank K (P.obj →ₗ[U (K:=K) (L:=L)] Q) := by
    rw [hk]
    exact (LinearEquiv.ofInjective f hf).finrank_eq.symm
  rw [← q.finrank_range_add_finrank_ker,hr,hn,add_comm]


variable {N : Type u} [AddCommGroup N] [Module K N] [Module (U (K:=K) (L:=L)) N]
  [IsScalarTower K (U (K:=K) (L:=L)) N] [SMulCommClass (U (K:=K) (L:=L)) K N]

/-- Composition multiplicities are invariant under actual module equivalence. -/
theorem characterMultiplicity_equiv (hM : IsInCategoryO K L H (nPos H Δ) M)
    (hN : IsInCategoryO K L H (nPos H Δ) N) (e : M ≃ₗ[U (K:=K) (L:=L)] N) :
    characterMultiplicity H Δ hM = characterMultiplicity H Δ hN := by
  unfold characterMultiplicity
  congr 1
  exact Subtype.ext (formalCharacter_eq_of_equiv e)

/-- Postcomposition with a module equivalence preserves the raw Hom space linearly. -/
def rawHomCongr (μ : H →ₗ[K] K) (e : M ≃ₗ[U (K:=K) (L:=L)] N) :
    ((ProjectiveClassification.P H Δ μ).obj →ₗ[U (K:=K) (L:=L)] M) ≃ₗ[K]
      ((ProjectiveClassification.P H Δ μ).obj →ₗ[U (K:=K) (L:=L)] N) where
  toFun f := e.toLinearMap.comp f
  invFun f := e.symm.toLinearMap.comp f
  left_inv f := by ext x; exact e.symm_apply_apply (f x)
  right_inv f := by ext x; exact e.apply_symm_apply (f x)
  map_add' f g := by ext x; exact e.map_add (f x) (g x)
  map_smul' c f := by ext x; exact (e.restrictScalars K).map_smul c (f x)

local instance : DecidableEq (H →ₗ[K] K) := Classical.decEq _

/-- The same Kronecker-delta formula on raw enveloping-linear maps. -/
theorem finrank_rawHom_simple (μ ν : H →ₗ[K] K) :
    Module.finrank K ((ProjectiveClassification.P H Δ μ).obj →ₗ[U (K:=K) (L:=L)]
      Verma.SimpleQuotient H Δ ν) = if μ = ν then 1 else 0 := by
  rw [← (rawHomEquiv H Δ (ProjectiveClassification.P H Δ μ)
    (Verma.simpleQuotient_isInCategoryO H Δ ν)).finrank_eq]
  exact ProjectiveHom.finrank_P_hom_simple H Δ μ ν

/-- The dimension of Hom from the projective cover is the actual composition multiplicity.
The proof follows the inductively constructed finite-length series and exact Hom additivity. -/
theorem finrank_rawHom_eq_characterMultiplicity (μ : H →ₗ[K] K)
    (hM : IsInCategoryO K L H (nPos H Δ) M) :
    (Module.finrank K ((ProjectiveClassification.P H Δ μ).obj →ₗ[U (K:=K) (L:=L)] M) : ℤ) =
      characterMultiplicity H Δ hM μ := by
  letI : IsNoetherianRing (U (K:=K) (L:=L)) := enveloping_isNoetherianRing
  have aux : ∀ {N : Type u} [AddCommGroup N] [Module (U (K:=K) (L:=L)) N],
      IsFiniteLength (U (K:=K) (L:=L)) N →
      ∀ [Module K N] [IsScalarTower K (U (K:=K) (L:=L)) N]
        [SMulCommClass (U (K:=K) (L:=L)) K N],
      ∀ hN : IsInCategoryO K L H (nPos H Δ) N,
      (Module.finrank K ((ProjectiveClassification.P H Δ μ).obj →ₗ[U (K:=K) (L:=L)] N) : ℤ) =
        characterMultiplicity H Δ hN μ := by
    intro N _ _ hN
    induction hN with
    | of_subsingleton =>
      intro _ _ _ hN
      have hz : characterMultiplicity H Δ hN = 0 := by
        apply characterMultiplicity_eq_list_sum H Δ hN []
        exact (hN.formalCharacter_eq_zero_iff H Δ).mpr inferInstance
      rw [hz,Finsupp.zero_apply,Module.finrank_zero_of_subsingleton,Nat.cast_zero]
    | @of_simple_quotient N _ _ Q _ hQ ih =>
      intro _ _ _ hN
      have hi := ih (hN.submodule Q)
      obtain ⟨ν,⟨e⟩⟩ := (hN.quotient Q).exists_simpleQuotient_equiv H Δ
      have hdim : Module.finrank K ((ProjectiveClassification.P H Δ μ).obj →ₗ[U (K:=K) (L:=L)] (N ⧸ Q)) =
          if μ = ν then 1 else 0 :=
        (rawHomCongr H Δ μ e).finrank_eq.trans (finrank_rawHom_simple H Δ μ ν)
      have hmult : characterMultiplicity H Δ (hN.quotient Q) = Finsupp.single ν (1 : ℤ) :=
        (characterMultiplicity_equiv H Δ (hN.quotient Q) (Verma.simpleQuotient_isInCategoryO H Δ ν) e).trans
          (characterMultiplicity_simple H Δ ν)
      rw [finrank_rawHom_add_submodule H Δ μ hN Q,Nat.cast_add,hi,
        characterMultiplicity_submodule_add_quotient H Δ hN Q,Finsupp.add_apply,hmult,hdim]
      by_cases he : μ = ν
      · simp [he]
      · simp [he,Ne.symm he]
  exact aux (hM.isFiniteLength H Δ) hM

/-- Humphreys 3.10(i), on the actual native Hom space of every object of category O. -/
theorem finrank_P_hom_eq_characterMultiplicity (μ : H →ₗ[K] K) (M : O H Δ) :
    (Module.finrank K (ProjectiveClassification.P H Δ μ ⟶ M) : ℤ) =
      characterMultiplicity H Δ M.property μ := by
  rw [(rawHomEquiv H Δ (ProjectiveClassification.P H Δ μ) M.property).finrank_eq]
  exact finrank_rawHom_eq_characterMultiplicity H Δ μ M.property

end BGG.ProjectiveMultiplicity
