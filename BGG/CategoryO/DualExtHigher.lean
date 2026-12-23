import BGG.CategoryO.DualExtOne

/-! Dimension shifting for contravariant equivalences in all Ext degrees (§§3.2, 6.10). -/
set_option Elab.async false
noncomputable section
namespace BGG.DualExt
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
universe u v w
variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [Abelian C]
  [Linear K C] [HasExt.{w} C]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable (K) {S : ShortComplex C} (hS : S.ShortExact) (Y : C)

def projectiveShift [Projective S.X₂] (n : ℕ) :
    Ext S.X₁ Y (n+1) ≃ₗ[K] Ext S.X₃ Y (n+2) := by
  let f := hS.extClass.precompOfLinear K Y (Nat.add_comm 1 (n+1))
  apply LinearEquiv.ofBijective f
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,ha⟩ := Ext.contravariant_sequence_exact₁ hS Y x (Nat.add_comm 1 (n+1)) hx
    rw [Ext.eq_zero_of_projective a,Ext.comp_zero] at ha
    exact ha.symm
  · exact fun x => Ext.contravariant_sequence_exact₃ hS Y x (Ext.eq_zero_of_projective _)
      (Nat.add_comm 1 (n+1))

def injectiveShift [Injective S.X₂] (n : ℕ) :
    Ext Y S.X₃ (n+1) ≃ₗ[K] Ext Y S.X₁ (n+2) := by
  let f := hS.extClass.postcompOfLinear K Y (rfl : n+1+1=n+2)
  let : Subsingleton (Ext Y S.X₂ (n+1)) := Ext.subsingleton_of_injective Y S.X₂ n
  let : Subsingleton (Ext Y S.X₂ (n+2)) := Ext.subsingleton_of_injective Y S.X₂ (n+1)
  apply LinearEquiv.ofBijective f
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,ha⟩ := Ext.covariant_sequence_exact₃ Y hS x (rfl : n+1+1=n+2) hx
    rw [Subsingleton.elim a 0,Ext.zero_comp] at ha
    exact ha.symm
  · exact fun x => Ext.covariant_sequence_exact₁ Y hS x (Subsingleton.elim _ _) rfl

variable (D : Cᵒᵖ ≌ C) [D.functor.Additive]
local notation "F" => CategoryTheory.Equivalence.functor D
local notation "d[" X "]" => CategoryTheory.Functor.obj (F) (Opposite.op X)
variable (hs : ∀ {X Y : C} (a : K) (f : X ⟶ Y),
    D.functor.map (a • f).op = a • D.functor.map f.op)

variable [EnoughProjectives C]

/-- In positive degree use the same projective presentation on the left and
its dual injective copresentation on the right. -/
def allEquiv (X Y : C) (n : ℕ) :
    Ext X Y n ≃ₗ[K] Ext d[Y] d[X] n := by
  induction n generalizing X with
  | zero =>
    exact (Ext.linearEquiv₀ (R := K)).trans ((homEquiv K D hs X Y).trans
      (Ext.linearEquiv₀ (R := K)).symm)
  | succ n ih =>
    cases n with
    | zero => exact oneEquiv K D hs X Y
    | succ n =>
      let S := ShortComplex.kernelSequence (Projective.π X)
      have h : S.ShortExact := presentation_exact X
      let : Projective S.X₂ := inferInstanceAs (Projective (Projective.over X))
      let T := S.op.map D.functor
      have ht : T.ShortExact := h.op.map_of_exact D.functor
      let : Injective T.X₂ := (D.map_injective_iff (op S.X₂)).mpr inferInstance
      exact (projectiveShift K h Y n).symm.trans
        ((ih S.X₁).trans (injectiveShift K ht d[Y] n))

end BGG.DualExt
