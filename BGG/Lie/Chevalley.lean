import BGG.Enveloping.Anti
import Mathlib.Algebra.Lie.Basis.Basic

/-! Consequences of the exact Chevalley generator equations.
The input is explicitly a linear anti-Lie map. Existence for a general split
semisimple Lie algebra is not asserted by this file. -/
noncomputable section
namespace BGG
namespace LieAntiInvolution
variable {K L ι : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [Finite ι]
  {H : LieSubalgebra K L} (b : LieAlgebra.Basis ι H)

/-- Squaring a bracket-reversing map that exchanges `e` and `f` is the identity,
because these generators Lie-generate the entire algebra. -/
theorem involutive_of_chevalley_generators (t : L →ₗ[K] L)
    (ht : ∀ x y, t ⁅x,y⁆ = ⁅t y,t x⁆)
    (he : ∀ i, t (b.e i) = b.f i) (hf : ∀ i, t (b.f i) = b.e i) :
    Function.Involutive t := by
  intro x
  have hx : x ∈ LieSubalgebra.lieSpan K L (Set.range b.e ∪ Set.range b.f) := by
    rw [b.span_ef]
    trivial
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [he, hf]
    · rw [hf, he]
  | zero => simp
  | add x y hx hy hx' hy' => simp [hx', hy']
  | smul c x hx hx' => simp [hx']
  | lie x y hx hy hx' hy' => rw [ht, ht, hx', hy']

/-- The Cartan generator equation follows from `h_i = [e_i,f_i]`. -/
theorem fixes_h_of_chevalley_generators (t : L →ₗ[K] L)
    (ht : ∀ x y, t ⁅x,y⁆ = ⁅t y,t x⁆)
    (he : ∀ i, t (b.e i) = b.f i) (hf : ∀ i, t (b.f i) = b.e i) (i : ι) :
    t (b.h i) = b.h i := by
  rw [← (b.sl2 i).lie_e_f, ht, hf, he]

/-- Package the proved involutivity; no involution hypothesis is needed. -/
def ofChevalleyGenerators (t : L →ₗ[K] L)
    (ht : ∀ x y, t ⁅x,y⁆ = ⁅t y,t x⁆)
    (he : ∀ i, t (b.e i) = b.f i) (hf : ∀ i, t (b.f i) = b.e i) :
    LieAntiInvolution K L where
  toLinearMap := t
  map_lie := ht
  involutive := involutive_of_chevalley_generators b t ht he hf

end LieAntiInvolution
end BGG
