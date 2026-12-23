import BGG.CategoryO.DualExtHigher
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! The linear comparisons needed for the self-Ext calculation of §6.9. -/
set_option Elab.async false
noncomputable section
namespace BGG.SyzygyExt
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
universe u v w
variable (K : Type u) [Field K] {C : Type v} [Category.{w} C] [Abelian C]
  [Linear K C] [HasExt.{w} C]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def firstIso {X X' : C} (e : X ≅ X') (Y : C) (n : ℕ) :
    Ext X Y n ≃ₗ[K] Ext X' Y n where
  __ := (Ext.mk₀ e.inv).precompOfLinear K Y (zero_add n)
  invFun x := (Ext.mk₀ e.hom).comp x (zero_add n)
  left_inv x := by
    change (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp x (zero_add n)) (zero_add n) = x
    rw [Ext.mk₀_comp_mk₀_assoc,e.hom_inv_id,Ext.mk₀_id_comp]
  right_inv x := by
    change (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp x (zero_add n)) (zero_add n) = x
    rw [Ext.mk₀_comp_mk₀_assoc,e.inv_hom_id,Ext.mk₀_id_comp]

def firstSum {J : Type*} [Fintype J] (X : J → C) [HasBiproduct X] (Y : C) (n : ℕ) :
    Ext (⨁ X) Y n ≃ₗ[K] (∀ i, Ext (X i) Y n) where
  __ := Ext.biproductAddEquiv (biproduct.isBilimit X) Y n
  map_smul' c e := by
    funext i
    exact Ext.comp_smul (Ext.mk₀ (biproduct.ι X i)) e (zero_add n) c

variable {S : ShortComplex C} (hs : S.ShortExact) (Y : C)

include hs in
theorem pull_injective (n : ℕ) (h : ∀ k, k+1=n → Subsingleton (Ext S.X₁ Y k)) :
    Function.Injective ((Ext.mk₀ S.g).precompOfLinear K Y (zero_add n)) := by
  cases n with
  | zero =>
    let : Epi S.g := hs.epi_g
    exact Ext.precomp_mk₀_injective_of_epi Y S.g
  | succ k =>
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z,hz⟩ := Ext.contravariant_sequence_exact₃ hs Y x hx (Nat.add_comm 1 k)
    rw [(h k rfl).elim z 0,Ext.comp_zero] at hz
    exact hz.symm

def pullEquiv (hs : S.ShortExact) (n : ℕ) (h : ∀ k, k+1=n → Subsingleton (Ext S.X₁ Y k))
    (h' : Subsingleton (Ext S.X₁ Y n)) :
    Ext S.X₃ Y n ≃ₗ[K] Ext S.X₂ Y n :=
  LinearEquiv.ofBijective ((Ext.mk₀ S.g).precompOfLinear K Y (zero_add n))
    ⟨pull_injective K hs Y n h,fun x => Ext.contravariant_sequence_exact₂ hs Y x (h'.elim _ 0)⟩

def shiftEquiv (hs : S.ShortExact) (n : ℕ)
    (hp : Subsingleton (Ext S.X₁ Y n) ∨ Subsingleton (Ext S.X₂ Y n))
    (hn : Subsingleton (Ext S.X₂ Y (n+1))) :
    Ext S.X₁ Y n ≃ₗ[K] Ext S.X₃ Y (n+1) := by
  let f := hs.extClass.precompOfLinear K Y (Nat.add_comm 1 n)
  apply LinearEquiv.ofBijective f
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    rcases hp with h|h
    · exact h.elim x _
    obtain ⟨a,ha⟩ := Ext.contravariant_sequence_exact₁ hs Y x (Nat.add_comm 1 n) hx
    rw [h.elim a 0,Ext.comp_zero] at ha
    exact ha.symm
  · exact fun x => Ext.contravariant_sequence_exact₃ hs Y x (hn.elim _ 0) (Nat.add_comm 1 n)

end BGG.SyzygyExt
