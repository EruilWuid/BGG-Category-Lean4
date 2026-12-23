import BGG.Lie.Chevalley
import BGG.Lie.ChevalleyGraph
import BGG.Lie.RootTriangular

/-! Existence of the actual Chevalley anti-involution over an algebraically
closed field of characteristic zero, from a semisimple generator basis. -/
noncomputable section
namespace BGG.Chevalley
open LieAlgebra
variable {K L ι : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [HasTrivialRadical K L]
  [Finite ι] {H : LieSubalgebra K L} (b : LieAlgebra.Basis ι H)

/-- Simultaneously negating positive and negative generators preserves the basis relations. -/
def signBasis : LieAlgebra.Basis ι H :=
  { b with
    e := -b.e
    f := -b.f
    sl2 := fun i =>
      { h_ne_zero := (b.sl2 i).h_ne_zero
        lie_e_f := by simp [neg_lie, lie_neg, (b.sl2 i).lie_e_f]
        lie_h_e_nsmul := by simp [lie_neg, (b.sl2 i).lie_h_e_nsmul]
        lie_h_f_nsmul := by simp [lie_neg, (b.sl2 i).lie_h_f_nsmul] }
    lie_h_e := fun i j => by simp [lie_neg, b.lie_h_e]
    lie_h_f := fun i j => by simp [lie_neg, b.lie_h_f]
    lie_e_f_ne := fun i j hij => by simp [neg_lie, lie_neg, b.lie_e_f_ne i j hij]
    span_ef := by
      rw [← Set.neg_range', ← Set.neg_range']
      have hu : -Set.range b.e ∪ -Set.range b.f = -(Set.range b.e ∪ Set.range b.f) := by
        ext x; simp
      rw [hu, LieSubalgebra.lieSpan_neg]
      exact b.span_ef }

/-- The genuine Chevalley Lie automorphism sends `h` to `-h`, `e` to `-f`, and `f` to `-e`. -/
def automorphism : L ≃ₗ⁅K⁆ L :=
  equivOfBases (Equiv.refl ι) b (signBasis b).symm (by ext i j; rfl)

@[simp] theorem automorphism_e (i : ι) : automorphism b (b.e i) = -b.f i := by
  exact equivOfBases_e (Equiv.refl ι) b (signBasis b).symm _ i

@[simp] theorem automorphism_f (i : ι) : automorphism b (b.f i) = -b.e i := by
  exact equivOfBases_f (Equiv.refl ι) b (signBasis b).symm _ i

/-- The Chevalley anti-map is the negative of the actual Lie automorphism. -/
def antiLinearMap : L →ₗ[K] L := -(automorphism b).toLinearMap

lemma antiLinearMap_lie (x y : L) :
    antiLinearMap b ⁅x,y⁆ = ⁅antiLinearMap b y, antiLinearMap b x⁆ := by
  change -(automorphism b) ⁅x,y⁆ = ⁅-(automorphism b) y, -(automorphism b) x⁆
  rw [LieEquiv.map_lie, neg_lie, lie_neg, neg_neg]
  exact lie_skew _ _

@[simp] theorem antiLinearMap_e (i : ι) : antiLinearMap b (b.e i) = b.f i := by
  simp [antiLinearMap]

@[simp] theorem antiLinearMap_f (i : ι) : antiLinearMap b (b.f i) = b.e i := by
  simp [antiLinearMap]

/-- The constructed Chevalley anti-involution: its existence is proved, not assumed. -/
def antiInvolution : BGG.LieAntiInvolution K L :=
  BGG.LieAntiInvolution.ofChevalleyGenerators b (antiLinearMap b)
    (antiLinearMap_lie b) (antiLinearMap_e b) (antiLinearMap_f b)

@[simp] theorem antiInvolution_e (i : ι) :
    (antiInvolution b).toLinearMap (b.e i) = b.f i := antiLinearMap_e b i

@[simp] theorem antiInvolution_f (i : ι) :
    (antiInvolution b).toLinearMap (b.f i) = b.e i := antiLinearMap_f b i

@[simp] theorem antiInvolution_h (i : ι) :
    (antiInvolution b).toLinearMap (b.h i) = b.h i :=
  BGG.LieAntiInvolution.fixes_h_of_chevalley_generators b (antiLinearMap b)
    (antiLinearMap_lie b) (antiLinearMap_e b) (antiLinearMap_f b) i

/-- The anti-involution fixes the entire Cartan subalgebra pointwise. -/
@[simp] theorem antiInvolution_cartan (h : H) :
    (antiInvolution b).toLinearMap (h : L) = h := by
  have hm : (h : L) ∈ Submodule.span K (Set.range b.h) := by
    rw [← b.coe_cartan_eq_span]
    exact h.property
  generalize hx : (h : L) = x at hm ⊢
  clear hx h
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact antiInvolution_h b i
  | zero => simp
  | add x y hx hy hx' hy' => simp [hx', hy']
  | smul c x hx hx' => simp [hx']

section Root
variable (H₀ : LieSubalgebra K L) [H₀.IsCartanSubalgebra]
  (Δ : (LieAlgebra.IsKilling.rootSystem H₀).Base)

/-- The actual anti-involution attached to the project's root-theoretic generator basis. -/
def rootAntiInvolution : BGG.LieAntiInvolution K L :=
  antiInvolution (BGG.Lie.RootTriangular.generatorBasis H₀ Δ)

@[simp] theorem rootAntiInvolution_cartan (h : H₀) :
    (rootAntiInvolution H₀ Δ).toLinearMap (h : L) = h :=
  antiInvolution_cartan (BGG.Lie.RootTriangular.generatorBasis H₀ Δ) h

@[simp] theorem rootAntiInvolution_e (i : Δ.support) :
    (rootAntiInvolution H₀ Δ).toLinearMap
      ((BGG.Lie.RootTriangular.generatorBasis H₀ Δ).e i) =
      (BGG.Lie.RootTriangular.generatorBasis H₀ Δ).f i :=
  antiInvolution_e (BGG.Lie.RootTriangular.generatorBasis H₀ Δ) i

@[simp] theorem rootAntiInvolution_f (i : Δ.support) :
    (rootAntiInvolution H₀ Δ).toLinearMap
      ((BGG.Lie.RootTriangular.generatorBasis H₀ Δ).f i) =
      (BGG.Lie.RootTriangular.generatorBasis H₀ Δ).e i :=
  antiInvolution_f (BGG.Lie.RootTriangular.generatorBasis H₀ Δ) i
end Root

end BGG.Chevalley




