import BGG.Verma.RootCosetSocle
import BGG.CategoryO.ContravariantDualMap

/-! The Verma socle identification and the exercise on nondegenerate contravariant submodules. -/

noncomputable section

namespace BGG.Verma

open LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "V" => UniversalEnvelopingAlgebra K (nNeg H Δ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

/-- Humphreys 4.2(c): the actual simple socle of any Verma module is a simple Verma. -/
theorem simple_submodule_is_verma (lam : H →ₗ[K] K)
    (S : Submodule U (Space H Δ lam)) (hS : IsAtom S) :
    ∃ ν, IsSimpleModule U (Space H Δ ν) ∧ Nonempty (Space H Δ ν ≃ₗ[U] S) := by
  obtain ⟨ν,⟨hχ,hq,hν⟩,_⟩ := existsUnique_simple_in_joint_fiber H Δ lam
  obtain ⟨f,hf⟩ := embeds_of_simple_of_central_and_coset H Δ lam ν hν hχ.symm hq.symm
  let e := LinearEquiv.ofInjective f hf
  letI := hν
  have hF : IsAtom f.range := isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr e.symm)
  have hmeet : f.range ⊓ S ≠ ⊥ := submodule_inf_ne_bot H Δ lam _ _ hF.ne_bot hS.ne_bot
  have hL := (hF.le_iff_eq hmeet).mp (inf_le_left : f.range ⊓ S ≤ f.range)
  have hR := (hS.le_iff_eq hmeet).mp (inf_le_right : f.range ⊓ S ≤ S)
  exact ⟨ν,hν,⟨e.trans (LinearEquiv.ofEq _ _ (hL.symm.trans hR))⟩⟩

/-- An epimorphism from a submodule of a Verma module to another Verma module is injective.
The proof works in the negative enveloping algebra, using a common left multiple. -/
theorem injective_of_surjective_from_verma_submodule (lam ν : H →ₗ[K] K)
    (Q : Submodule U (Space H Δ lam)) (f : Q →ₗ[U] Space H Δ ν)
    (hs : Function.Surjective f) : Function.Injective f := by
  letI : IsDomain V := enveloping_isDomain
  letI : IsNoetherianRing V := enveloping_isNoetherianRing
  obtain ⟨z,hz⟩ := hs (generator H Δ ν)
  have hz0 : z.val ≠ 0 := by
    intro he
    have hq : z = 0 := Subtype.ext he
    rw [hq,map_zero] at hz
    exact generator_ne_zero H Δ ν hz.symm
  let E := pbwEquiv H Δ lam
  let Fb := pbwEquiv H Δ ν
  let ι := PBW.envelopingMap (nNeg H Δ).incl
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hnon
  have hx0 : x.val ≠ 0 := fun he => hnon (Subtype.ext he)
  obtain ⟨a,b,he,hn⟩ := Enveloping.exists_nonzero_common_left_multiple (E x.val) (E z.val)
    ((map_ne_zero_iff E E.injective).mpr hx0) ((map_ne_zero_iff E E.injective).mpr hz0)
  have hq : ι a • x = ι b • z := by
    apply Subtype.ext
    apply E.injective
    change pbwEquiv H Δ lam (PBW.envelopingMap (nNeg H Δ).incl a • x.val) =
      pbwEquiv H Δ lam (PBW.envelopingMap (nNeg H Δ).incl b • z.val)
    rw [pbwEquiv_negative_smul,pbwEquiv_negative_smul]
    exact he
  have hf := congrArg f hq
  rw [map_smul,map_smul,hx,hz,smul_zero] at hf
  have hB : b = 0 := by
    have hh := congrArg Fb hf
    change pbwEquiv H Δ ν 0 =
      pbwEquiv H Δ ν (PBW.envelopingMap (nNeg H Δ).incl b • generator H Δ ν) at hh
    rw [map_zero,pbwEquiv_negative_smul,pbwEquiv_generator,mul_one] at hh
    exact hh.symm
  apply hn
  rw [he,hB,zero_mul]

/-- Humphreys 4.1 exercise: a nonzero Verma submodule with a nondegenerate contravariant form is simple. -/
theorem submodule_simple_of_nondegenerate (lam : H →ₗ[K] K)
    (Q : Submodule U (Space H Δ lam)) (hQ : Q ≠ ⊥)
    (τ : LieAntiInvolution K L) (hτ : ∀ h : H, τ.toLinearMap h = h)
    (B : LinearMap.BilinForm K Q) (hB : IsContravariant τ B) (hnd : B.Nondegenerate) :
    IsAtom Q := by
  obtain ⟨S,hS,hleast⟩ := exists_least_simple_submodule H Δ lam
  obtain ⟨ν,hν,⟨e⟩⟩ := simple_submodule_is_verma H Δ lam S hS
  let i : Space H Δ ν →ₗ[U] Q := (Submodule.inclusion (hleast Q hQ)).comp e.toLinearMap
  have hi : Function.Injective i := (Submodule.inclusion_injective (hleast Q hQ)).comp e.injective
  letI := hν
  have hmax : maximalSubmodule H Δ ν = ⊥ := (maximalSubmodule_eq_bot_iff_simple H Δ ν).mpr hν
  let d := Submodule.quotEquivOfEqBot (maximalSubmodule H Δ ν) hmax
  let j : SimpleQuotient H Δ ν →ₗ[U] Q := i.comp d.toLinearMap
  have hj : Function.Injective j := hi.comp d.injective
  letI : IsNoetherianRing U := enveloping_isNoetherianRing
  let hO := (isInCategoryO H Δ lam).submodule Q
  letI := lieRingModuleOfEnveloping (k := K) (g := L) (M := Q)
  letI := lieModuleOfEnveloping (k := K) (g := L) (M := Q)
  letI := simpleLieRingModule H Δ ν
  letI := simpleLieModule H Δ ν
  letI := τ.dualLieRingModule (M := Q)
  letI := τ.dualLieModule (M := Q)
  letI := τ.weightDualEnvelopingModule (M := Q) H (adjoint_weightSemisimple H)
  letI := τ.dualLieRingModule (M := SimpleQuotient H Δ ν)
  letI := τ.dualLieModule (M := SimpleQuotient H Δ ν)
  letI := τ.weightDualEnvelopingModule (M := SimpleQuotient H Δ ν) H (adjoint_weightSemisimple H)
  let D := τ.weightDualSubmodule (M := SimpleQuotient H Δ ν) H (adjoint_weightSemisimple H)
  obtain ⟨δ⟩ := simpleQuotient_dual_equiv H Δ τ hτ ν
  let g := (τ.weightDualEnvelopingMap H (adjoint_weightSemisimple H) (envelopingLinearMapToLie j)).comp
    (hB.toWeightDual H (adjoint_weightSemisimple H) hO.2.1)
  let f : Q →ₗ[U] Space H Δ ν := d.toLinearMap.comp (δ.toLinearMap.comp g)
  have hf : f ≠ 0 := by
    intro he
    have hz (v : Q) : g v = 0 := by
      have hc := LinearMap.congr_fun he v
      exact δ.injective (d.injective (hc.trans (map_zero d).symm) |>.trans (map_zero δ).symm)
    have annihilates : ∀ v : Q, B v (j (simpleGenerator H Δ ν)) = 0 := fun v =>
      congrArg (fun a : D => a.val (simpleGenerator H Δ ν)) (hz v)
    have hc := hnd.2 _ annihilates
    exact simpleGenerator_ne_zero H Δ ν (hj (hc.trans (map_zero j).symm))
  have hs := LinearMap.surjective_of_ne_zero hf
  have hinj := injective_of_surjective_from_verma_submodule H Δ lam ν Q f hs
  exact isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr (LinearEquiv.ofBijective f ⟨hinj,hs⟩))

end BGG.Verma

