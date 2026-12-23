import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.Group

/-! A general count for the distinct points above a prescribed image in a
map of finite orbits. Only an inclusion of stabilizers is required. -/
set_option Elab.async false
noncomputable section
namespace BGG.Weight
open MulAction
variable {G X I : Type*} [Group G] [Finite G] [MulAction G X] (x y : X)
  (w : G) (f : I → G)
set_option maxHeartbeats 900000

omit [Finite G] in
theorem stabilizer_representatives (h : stabilizer G x ≤ stabilizer G y)
    (hs : ∀ i, f i • y = w • y)
    (hi : Function.Injective (fun i => f i • x))
    (hf : ∀ v : G, v • y = w • y → ∃ i, f i • x = v • x) :
    Nonempty ((I × stabilizer G x) ≃ stabilizer G y) := by
  have hm (i : I) : w⁻¹ * f i ∈ stabilizer G y := by
    rw [mem_stabilizer_iff,mul_smul,hs,inv_smul_smul]
  let g : I × stabilizer G x → stabilizer G y := fun z =>
    ⟨w⁻¹ * f z.1 * z.2.val,(stabilizer G y).mul_mem (hm _) (h z.2.property)⟩
  refine ⟨Equiv.ofBijective g ⟨?_,?_⟩⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ he
    have he' : f i * a.val = f j * b.val := by
      have ht : w⁻¹ * f i * a.val = w⁻¹ * f j * b.val := congrArg Subtype.val he
      rw [mul_assoc,mul_assoc] at ht
      exact mul_left_cancel ht
    have hact := congrArg (fun u : G => u • x) he'
    change (f i * a.val) • x = (f j * b.val) • x at hact
    rw [mul_smul,mul_smul,mem_stabilizer_iff.mp a.property,mem_stabilizer_iff.mp b.property] at hact
    obtain rfl := hi hact
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel he'))
  · intro b
    have hv : (w*b.val) • y = w • y := by rw [mul_smul,mem_stabilizer_iff.mp b.property]
    obtain ⟨i,hi'⟩ := hf (w*b.val) hv
    have ha : (f i)⁻¹ * (w*b.val) ∈ stabilizer G x := by
      rw [mem_stabilizer_iff,mul_smul,← hi',inv_smul_smul]
    refine ⟨⟨i,⟨_,ha⟩⟩,Subtype.ext ?_⟩
    change w⁻¹ * f i * ((f i)⁻¹ * (w*b.val)) = b.val
    group

theorem stabilizer_fiber_card (h : stabilizer G x ≤ stabilizer G y)
    (hs : ∀ i, f i • y = w • y)
    (hi : Function.Injective (fun i => f i • x))
    (hf : ∀ v : G, v • y = w • y → ∃ i, f i • x = v • x) :
    Nat.card I = (stabilizer G x).relIndex (stabilizer G y) := by
  obtain ⟨e⟩ := stabilizer_representatives x y w f h hs hi hf
  have hc := Nat.card_congr e
  rw [Nat.card_prod] at hc
  have he := Subgroup.relIndex_mul_card (stabilizer G x) (stabilizer G y)
  rw [inf_eq_left.mpr h] at he
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=stabilizer G x)) (hc.trans he.symm)

end BGG.Weight
