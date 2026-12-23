import BGG.Weight.RootPairingWords

/-! Opposite bases and the relabeling of simple walls. No spanning
hypothesis on the ambient vector space is required. -/
set_option Elab.async false
noncomputable section
namespace BGG.RootWords.Parabolic
open Module
open scoped Classical
variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N)
  (B : P.Base)
local notation "W" => RootPairing.weylGroup P
local notation "σ" => RootPairing.weylGroupToPerm P
local notation "s" => simple P B
local notation "t" => RootPairing.weylGroup.ofIdx P
local notation "ℓ" => length P B
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false



def negativeAut : P.Aut where
  weightMap := -LinearMap.id
  coweightMap := -LinearMap.id
  indexEquiv := letI := P.indexNeg; Equiv.neg ι
  weight_coweight_transpose := by
    ext x y
    change P.toLinearMap (-y) x = P.toLinearMap y (-x)
    rw [map_neg,LinearMap.neg_apply,map_neg]
  root_weightMap := by
    funext a
    change -P.root a = P.root (P.reflectionPerm a a)
    rw [RootPairing.root_reflectionPerm,RootPairing.reflection_apply_self]
  coroot_coweightMap := by
    funext a
    change -P.coroot a = P.coroot (P.reflectionPerm a a)
    rw [RootPairing.coroot_reflectionPerm,RootPairing.coreflection_apply_self]
  bijective_weightMap := neg_bijective
  bijective_coweightMap := neg_bijective

def opposite := B.map (negativeAut P)

def oppositeLabel : B.support ≃ (opposite P B).support := by
  let f := (negativeAut P).indexEquiv
  have he (a : ι) : f a ∈ (opposite P B).support ↔ a ∈ B.support := by
    rw [opposite,B.support_map_eq]
    constructor
    · intro h
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
      exact f.injective he ▸ hi
    · exact fun h => Finset.mem_image_of_mem f h
  exact {
    toFun := fun a => ⟨f a,(he a).mpr a.property⟩
    invFun := fun a => ⟨f.symm a,(he _).mp ((f.apply_symm_apply a.val).symm ▸ a.property)⟩
    left_inv := fun a => Subtype.ext (f.symm_apply_apply _)
    right_inv := fun a => Subtype.ext (f.apply_symm_apply _) }

omit [CharZero K] in
theorem oppositeLabel_val (i : B.support) :
    (oppositeLabel P B i).val = P.reflectionPerm i i := rfl

omit [CharZero K] in
theorem opposite_coroot (i : B.support) :
    P.coroot (oppositeLabel P B i).val = -P.coroot i.val := by
  rw [oppositeLabel_val,RootPairing.coroot_reflectionPerm,RootPairing.coreflection_apply_self]

variable [P.IsCrystallographic] [P.IsReduced] [Fintype ι]
theorem opposite_simple (i : B.support) :
    simple P (opposite P B) (oppositeLabel P B i) = s i := by
  unfold simple
  rw [oppositeLabel_val]
  have he := reflection_conjugate P (s i) i.val
  change t (P.reflectionPerm i i) = s i * s i * (s i)⁻¹ at he
  rw [he,simple_mul_self,one_mul,simple_inv]
  rfl

end BGG.RootWords.Parabolic
