import BGG.Examples.Sl2.Casimir
import BGG.Examples.Sl2.Embedding
import BGG.Examples.Sl2.Linkage
import BGG.CategoryO.WeightExact
import BGG.CategoryO.Category

/-! A scalar Casimir forces a two-Verma extension to split in rank one. -/
set_option Elab.async false
noncomputable section
namespace BGG.Sl2
open Module LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "H" => diagonalSubalgebra
set_option maxHeartbeats 1150000
open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
local notation "R" => rootSystem H
local notation "Δ" => standardBase
local notation "U" => Verma.U
local notation "w" => diagonalWeight
open BGG.Weight
local notation "dot" => Center.dotAction H Δ
local notation "s₁" => weylSimple H Δ simpleIndex
local notation "cc" => Center.centralCharacter H Δ
open CategoryTheory
open scoped ModuleCat.Algebra
local notation "X" => Verma.ι e
local notation "Y" => Verma.ι f
local notation "Z" => Verma.ι h
local notation "V" => BGG.Verma.Space H Δ
local notation "v₀" => BGG.Verma.generator H Δ
set_option backward.isDefEq.respectTransparency false

/-- The lowering operator on any Verma is injective, even on singular weights. -/
theorem lowering_injective (z : ℂ) : Function.Injective (fun x : V (w z) => Y • x) := by
  let a := vermaComparison z
  intro x y he
  have hz := congrArg (fun t => Verma.quotientEquiv z (a t)) he
  simp only [map_smul,Verma.quotientEquiv_ι_smul,Verma.representation_f] at hz
  exact a.injective ((Verma.quotientEquiv z).injective (Verma.shift_injective 0 hz))

theorem upper_kills_generator (z : ℂ) : X • v₀ (w z) = 0 := by
  apply (vermaComparison z).injective
  rw [map_smul,vermaComparison_generator,Verma.e_generator,map_zero]

variable (E : CategoryO.{0,0,0} ℂ Algebra H (nPos H Δ))

/-- A Cartan eigenvector lift of a Verma generator. -/
theorem lift_weight (z : ℂ) (p : E.obj →ₗ[U] V (w z)) (hp : Function.Surjective p) :
    ∃ t : E.obj, p t = v₀ (w z) ∧ Z • t = z • t := by
  let := lieRingModuleOfEnveloping (k := ℂ) (g := Algebra) (M := E.obj)
  let := lieModuleOfEnveloping (k := ℂ) (g := Algebra) (M := E.obj)
  let := BGG.Verma.lieRingModule H Δ (w z)
  let := BGG.Verma.lieModule H Δ (w z)
  have hv : v₀ (w z) ∈ LieModule.weightSpace (V (w z)) (w z) :=
    (LieModule.mem_weightSpace _ _).mpr (HighestWeightQuotient.cartan_generator H (nPos H Δ) (w z))
  have ho : IsInCategoryO ℂ Algebra H (nPos H Δ) E.obj := E.property
  obtain ⟨t,ht,htp⟩ := exists_weight_preimage ho.2.1 ((envelopingLinearMapToLie p).restrictLie H) hp (w z) hv
  have htz := (LieModule.mem_weightSpace (w z) t).mp ht hInDiagonal
  rw [diagonalWeight_h] at htz
  exact ⟨t,htp,htz⟩

/-- A highest-weight lift produces an actual enveloping-linear section. -/
theorem section_of_highest (z : ℂ) (p : E.obj →ₗ[U] V (w z)) (t : E.obj)
    (ht : p t = v₀ (w z)) (hh : Z • t = z • t) (he : X • t = 0) :
    ∃ s : V (w z) →ₗ[U] E.obj, p.comp s = LinearMap.id := by
  have hr : ∀ j, (Verma.relations z j).1 • t = (Verma.relations z j).2 • t := by
    intro j
    fin_cases j
    · change X • t = (0:ℂ) • t
      rw [he,zero_smul]
    · exact hh
  let b := RelationQuotient.universalMapOfScalar (Verma.relations z) hr
  let s := b.comp (vermaComparison z).toLinearMap
  refine ⟨s,?_⟩
  apply HighestWeightQuotient.hom_ext H (nPos H Δ) (w z)
  change p (b (vermaComparison z (v₀ (w z)))) = v₀ (w z)
  rw [vermaComparison_generator,show b (Verma.generator z) = t from
    RelationQuotient.universalMapOfScalar_generator _ _,ht]

/-- The scalar Casimir would kill the raising defect, hence force splitting. -/
theorem split_of_scalar_casimir (a z : ℂ)
    (i : V (w a) →ₗ[U] E.obj) (p : E.obj →ₗ[U] V (w z))
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p)
    (hsc : ∀ x : E.obj, casimir • x = eigenvalue z • x) :
    ∃ s : V (w z) →ₗ[U] E.obj, p.comp s = LinearMap.id := by
  obtain ⟨t,ht,hh⟩ := lift_weight E z p hp
  apply section_of_highest E z p t ht hh
  have ht' := casimir_weight z t hh
  rw [hsc] at ht'
  have h4 : (4:ℂ) • (Y • (X • t)) = 0 := add_left_cancel (ht'.symm.trans (add_zero _).symm)
  have hz := (smul_eq_zero.mp h4).resolve_left (by norm_num)
  obtain ⟨v,hv⟩ := (hex (X • t)).mp (by rw [map_smul,ht,upper_kills_generator])
  have hv0 : v = 0 := by
    apply lowering_injective a
    change Y • v = Y • (0 : V (w a))
    apply hi
    rw [map_smul,hv,hz,smul_zero,map_zero]
  rw [← hv,hv0,map_zero]

/-- A section gives a retraction by subtracting the projected component. -/
theorem retract_of_section {R₀ A B C : Type*} [Ring R₀]
    [AddCommGroup A] [Module R₀ A] [AddCommGroup B] [Module R₀ B]
    [AddCommGroup C] [Module R₀ C]
    (i : A →ₗ[R₀] B) (p : B →ₗ[R₀] C)
    (hi : Function.Injective i) (he : Function.Exact i p)
    (s : C →ₗ[R₀] B) (hs : p.comp s = LinearMap.id) :
    ∃ r : B →ₗ[R₀] A, r.comp i = LinearMap.id := by
  let q := (LinearMap.id : Module.End R₀ B) - s.comp p
  have hq (x : B) : q x ∈ i.range := by
    apply (he _).mp
    change p (x - s (p x)) = 0
    rw [map_sub,show p (s (p x)) = p x from LinearMap.congr_fun hs _,sub_self]
  let l := LinearEquiv.ofInjective i hi
  refine ⟨l.symm.toLinearMap.comp (q.codRestrict i.range hq),?_⟩
  apply LinearMap.ext
  intro x
  change l.symm ((q.codRestrict i.range hq) (i x)) = x
  apply l.injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change i x - s (p (i x)) = i x
  rw [(he _).mpr ⟨x,rfl⟩,map_zero,sub_zero]

end BGG.Sl2
