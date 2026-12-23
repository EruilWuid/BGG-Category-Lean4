import BGG.CategoryO.ProjectiveMultiplicity
import BGG.CategoryO.StandardFiltrationCharacter
import BGG.CategoryO.ProjectiveFlags

/-! A nonzero simple quotient of a projective splits off its actual projective cover. -/

noncomputable section

namespace BGG.ProjectiveClassification

open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
private abbrev CoverCategory := CategoryO.{u,u,u} K L H (nPos H Δ)
local notation "O" => CoverCategory H Δ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4900000

/-- A simple quotient yields a splitting into the genuine projective cover and its
actual kernel complement. Both standard-character vectors add across the splitting. -/
theorem split_cover_of_simple_quotient (X : O) [Projective X] (μ : H →ₗ[K] K)
    (q : X ⟶ NativeVermaExtensions.simpleObj H Δ μ) (hq : q ≠ 0) :
    ∃ Y : O, Projective Y ∧ Nonempty (X.obj ≃ₗ[U] (P H Δ μ).obj × Y.obj) ∧
      vermaMultiplicity H Δ X.property =
        vermaMultiplicity H Δ (P H Δ μ).property+vermaMultiplicity H Δ Y.property := by
  letI : IsNoetherianRing U := enveloping_isNoetherianRing
  let C := simpleCover H Δ μ
  letI : IsSimpleModule U (NativeVermaExtensions.simpleObj H Δ μ).obj :=
    Verma.simpleQuotient_isSimple H Δ μ
  have hq' : Function.Surjective q.hom.hom := LinearMap.surjective_of_ne_zero
    (fun h => hq (ObjectProperty.hom_ext _ (ModuleCat.hom_ext h)))
  letI : Epi C.q := (categoryO_epi_iff_surjective H (nPos H Δ) C.q).mpr C.surjective
  obtain ⟨f,hf⟩ := Projective.factors q C.q
  have hf' : Function.Surjective f.hom.hom := by
    apply C.essential.surjective_of_comp H Δ f
    rw [hf]
    exact hq'
  letI : Epi f := (categoryO_epi_iff_surjective H (nPos H Δ) f).mpr hf'
  letI : Projective (P H Δ μ) := P_projective H Δ μ
  obtain ⟨s,hs⟩ := Projective.factors (𝟙 (P H Δ μ)) f
  let p := f.hom.hom
  let j := s.hom.hom
  have hp (x : (P H Δ μ).obj) : p (j x) = x := by
    exact DFunLike.congr_fun (congrArg (fun a => a.hom.hom) hs) x
  let Q := p.ker
  let Y := ProjectiveMultiplicity.obj H Δ (X.property.submodule Q)
  let r : X.obj →ₗ[U] Q := (LinearMap.id-j.comp p).codRestrict Q (by
    intro x
    change p (x-j (p x)) = 0
    rw [map_sub,hp,sub_self])
  let η : Y ⟶ X := ObjectProperty.homMk (ModuleCat.ofHom Q.subtype)
  let π : X ⟶ Y := ObjectProperty.homMk (ModuleCat.ofHom r)
  have hπ : η ≫ π = 𝟙 Y := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    ext y
    change y.val-j (p y.val) = y.val
    rw [show p y.val=0 from y.property,map_zero,sub_zero]
  let hret : Retract Y X := ⟨η,π,hπ⟩
  let a : X.obj →ₗ[U] (P H Δ μ).obj × Q := LinearMap.prod p r
  let b : (P H Δ μ).obj × Q →ₗ[U] X.obj := j.coprod Q.subtype
  have ha : b.comp a = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change j (p x)+(x-j (p x)) = x
    abel
  have hb : a.comp b = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    have hy : p y.val = 0 := y.property
    apply Prod.ext
    · change p (j x+y.val) = x
      rw [map_add,hp,hy,add_zero]
    · apply Subtype.ext
      change j x+y.val-j (p (j x+y.val)) = y.val
      rw [map_add,hp,hy,add_zero]
      abel
  have he : Function.Exact Q.subtype p := by
    intro x
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
  refine ⟨Y,hret.projective,⟨LinearEquiv.ofLinear a b hb ha⟩,?_⟩
  rw [add_comm]
  exact vermaMultiplicity_add_of_exact H Δ Y.property X.property (P H Δ μ).property Q.subtype p
    Q.injective_subtype hf' he

end BGG.ProjectiveClassification