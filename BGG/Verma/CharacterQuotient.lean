import BGG.Verma.RelationsLinear
import BGG.Enveloping.PBW.Blocks
import BGG.Enveloping.Action

/-! PBW structure of induction from a one-dimensional Lie character. -/
noncomputable section
namespace BGG.CharacterQuotient
open TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k L N B : Type*} [CommRing k]
  [LieRing L] [LieAlgebra k L] [LieRing N] [LieAlgebra k N]
  [LieRing B] [LieAlgebra k B]
local notation "UL" => UniversalEnvelopingAlgebra k L
local notation "UN" => UniversalEnvelopingAlgebra k N
local notation "UB" => UniversalEnvelopingAlgebra k B
variable (f : N →ₗ⁅k⁆ L) (g : B →ₗ⁅k⁆ L) (χ : B →ₗ⁅k⁆ k)

def relations : B → UL × k := fun x => (UniversalEnvelopingAlgebra.ι k (g x), χ x)
abbrev Space := RelationQuotient (relations g χ)
def generator : Space g χ := RelationQuotient.generator (relations g χ)
def character : UB →ₐ[k] k := UniversalEnvelopingAlgebra.lift k χ
@[simp] theorem character_iota (x : B) : character χ (UniversalEnvelopingAlgebra.ι k x) = χ x :=
  UniversalEnvelopingAlgebra.lift_ι_apply _ _ _

def contraction : UN ⊗[k] UB →ₗ[k] UN :=
  (TensorProduct.rid k UN).toLinearMap.comp
    (TensorProduct.map LinearMap.id (character χ).toLinearMap)
@[simp] theorem contraction_tmul (x : UN) (y : UB) :
    contraction (N := N) χ (x ⊗ₜ[k] y) = character χ y • x := by
  simp [contraction]

theorem contraction_right_mul (t : UN ⊗[k] UB) (z : UB) :
    contraction χ (PBW.tensorRightMul z t) = character χ z • contraction χ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [PBW.tensorRightMul, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.mulRight_apply, contraction_tmul, map_mul, mul_smul]
    exact smul_comm _ _ _
  | add x y hx hy => simp [hx, hy, smul_add]

variable (factorization : TensorProduct k (UniversalEnvelopingAlgebra k N) (UniversalEnvelopingAlgebra k B) ≃ₗ[k] UniversalEnvelopingAlgebra k L)
  (hE : ∀ x y, factorization (x ⊗ₜ[k] y) = PBW.envelopingMap f x * PBW.envelopingMap g y)
include hE in
theorem factor_right_mul (t : UN ⊗[k] UB) (z : UB) :
    factorization (PBW.tensorRightMul z t) = factorization t * PBW.envelopingMap g z := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [PBW.tensorRightMul, hE, mul_assoc]
  | add x y hx hy => simp [hx, hy, add_mul]

def projection : UL →ₗ[k] UN := (contraction χ).comp factorization.symm.toLinearMap
include hE in
theorem projection_right_mul (u : UL) (z : UB) :
    projection χ factorization (u * PBW.envelopingMap g z) = character χ z • projection χ factorization u := by
  have he := factor_right_mul f g factorization hE (factorization.symm u) z
  rw [factorization.apply_symm_apply] at he
  rw [← he]
  simpa only [projection, LinearMap.comp_apply, LinearEquiv.coe_coe,
    factorization.symm_apply_apply] using contraction_right_mul χ (factorization.symm u) z
include hE in
theorem projection_relations (u : UL) (x : B) :
    projection χ factorization (u * (relations g χ x).1) =
      (relations g χ x).2 • projection χ factorization u := by
  simpa only [relations, PBW.envelopingMap_iota, character_iota] using
    projection_right_mul f g χ factorization hE u (UniversalEnvelopingAlgebra.ι k x)
include hE in
theorem projection_left (x : UN) : projection χ factorization (PBW.envelopingMap f x) = x := by
  have he := hE x 1
  simp only [map_one, mul_one] at he
  rw [← he]
  simp [projection]
include hE in
@[simp] theorem projection_one : projection χ factorization 1 = 1 := by
  simpa only [map_one] using projection_left f g χ factorization hE 1

def fromQuotient : Space g χ →ₗ[k] UN :=
  RelationQuotient.linearDesc (relations g χ) (projection χ factorization)
    (projection_relations f g χ factorization hE)

def toQuotient : UN →ₗ[k] Space g χ :=
  (((relationIdeal (relations g χ)).mkQ).restrictScalars k).comp (PBW.envelopingMap f).toLinearMap
@[simp] theorem toQuotient_apply (x : UN) :
    toQuotient f g χ x = Submodule.Quotient.mk (PBW.envelopingMap f x) := rfl
@[simp] theorem fromQuotient_mk (u : UL) :
    fromQuotient f g χ factorization hE (Submodule.Quotient.mk u) = projection χ factorization u := rfl
@[simp] theorem fromQuotient_toQuotient (x : UN) :
    fromQuotient f g χ factorization hE (toQuotient f g χ x) = x :=
  projection_left f g χ factorization hE x

/-- The defining Lie character relation extends to the entire enveloping algebra. -/
theorem character_smul_generator (z : UB) :
    PBW.envelopingMap g z • generator g χ = character χ z • generator g χ := by
  induction z using enveloping_induction with
  | hscalar r => simp [character, AlgHom.commutes]
  | hlie x =>
    simpa only [PBW.envelopingMap_iota, character_iota, generator, relations] using
      RelationQuotient.relation (relations g χ) x
  | hmul a b ha hb =>
    rw [map_mul, mul_smul, hb, smul_comm, ha, ← mul_smul, map_mul, mul_comm]
  | hadd a b ha hb => simp only [map_add, add_smul, ha, hb]

include hE in
theorem toQuotient_projection (u : UL) :
    toQuotient f g χ (projection χ factorization u) = Submodule.Quotient.mk u := by
  obtain ⟨t, rfl⟩ := factorization.surjective u
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    change toQuotient f g χ (contraction χ (factorization.symm (factorization (x ⊗ₜ[k] y)))) = _
    rw [factorization.symm_apply_apply, contraction_tmul, map_smul, hE]
    have hy := character_smul_generator g χ y
    have hm := congrArg (fun v => PBW.envelopingMap f x • v) hy
    simpa only [generator, RelationQuotient.generator, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, mul_smul_comm, mul_one, smul_comm, toQuotient_apply] using hm.symm
  | add x y hx hy => simp only [map_add, Submodule.Quotient.mk_add, hx, hy]

def pbwEquiv : Space g χ ≃ₗ[k] UN where
  __ := fromQuotient f g χ factorization hE
  invFun := toQuotient f g χ
  left_inv v := by
    obtain ⟨u, hu⟩ := (relationIdeal (relations g χ)).mkQ_surjective v
    subst v
    exact toQuotient_projection f g χ factorization hE u
  right_inv x := fromQuotient_toQuotient f g χ factorization hE x
@[simp] theorem pbwEquiv_generator : pbwEquiv f g χ factorization hE (generator g χ) = 1 :=
  projection_one f g χ factorization hE

include hE in
theorem generator_ne_zero [Nontrivial UN] : generator g χ ≠ 0 := by
  intro hz
  have he := pbwEquiv_generator f g χ factorization hE
  rw [hz, map_zero] at he
  exact zero_ne_one he
end BGG.CharacterQuotient




