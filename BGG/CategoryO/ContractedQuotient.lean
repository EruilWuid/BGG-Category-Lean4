import BGG.CategoryO.BruhatContraction
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Any quotient of cycles by boundaries vanishes after a functor
that contracts the differential and preserves the two outer maps.
The statement allows an additional augmentation condition on cycles. -/
set_option Elab.async false
noncomputable section
namespace BGG.BruhatMatching
open CategoryTheory CategoryTheory.Limits
variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
set_option maxHeartbeats 1500000

theorem contraction_split {A X : C} (i : A ⟶ X) [Mono i] (a : X ⟶ A) (d k : X ⟶ X)
    (hi : i ≫ d = 0) (ha : a ≫ i = d) (hk : d ≫ k + k ≫ d = 𝟙 X) :
    (i ≫ k) ≫ a = 𝟙 A := by
  apply (cancel_mono i).mp
  have he := congrArg (fun z => i ≫ z) hk
  rw [Preadditive.comp_add,← Category.assoc,hi,zero_comp,zero_add,Category.comp_id] at he
  rw [Category.assoc,ha,Category.assoc,Category.id_comp]
  exact he

theorem contracted_quotient {A X Y : C} (i : A ⟶ X) (a : X ⟶ A)
    (d : X ⟶ X) (p : A ⟶ Y)
    (hi : i ≫ d = 0) (ha : a ≫ i = d) (hp : a ≫ p = 0)
    (F : C ⥤ D) [F.Additive] [Mono (F.map i)] [Epi (F.map p)]
    (hc : ∃ k, F.map d ≫ k + k ≫ F.map d = 𝟙 _) : IsZero (F.obj Y) := by
  obtain ⟨k,hk⟩ := hc
  have he := contraction_split (F.map i) (F.map a) (F.map d) k
    (by rw [← F.map_comp,hi,F.map_zero]) (by rw [← F.map_comp,ha]) hk
  have hz : F.map p = 0 := by
    calc
      _ = ((F.map i ≫ k) ≫ F.map a) ≫ F.map p := by rw [he,Category.id_comp]
      _ = _ := by rw [Category.assoc,← F.map_comp,hp,F.map_zero,comp_zero]
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_epi (F.map p)).mp
  rw [Category.comp_id,comp_zero,hz]

end BGG.BruhatMatching
