import BGG.Verma.WeakBGGScalarMatrix
import BGG.Weight.WeylBruhatLongestReverse
import BGG.Weight.WeylBruhatGlobalPropagation

noncomputable section
namespace BGG.Verma.WeakBGGCoverNonzero
open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular WeakBGGCanonicalBiproduct WeakBGGScalarMatrix Weight
open scoped Classical BigOperators
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
local notation "len" => RootWords.length (rootSystem H) Δ
local notation "t" => RootWords.longest (rootSystem H) Δ

theorem scalar_support {n : ℕ} (w : Layer H Δ (n+1)) (v : Layer H Δ n)
    (hs : scalar H Δ lam hlam w v ≠ 0) : WeylBruhatLE H Δ v.val w.val := by
  have hn : (component H Δ lam hlam w v).hom.hom ≠ 0 := by
    intro hz
    apply hs
    apply (scalar_zero_iff H Δ lam hlam w v).mpr
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact hz
  exact (dominant_strongLinkage_iff_weylBruhatLE H Δ hlam w.val v.val).mp
    ((embeds_iff_strongLinkage H Δ _ _).mp ⟨_, hom_injective H Δ _ hn⟩)

def entry (a b : (rootSystem H).weylGroup) : K :=
  if h : len (a*t) = len (b*t)+1 then
    scalar H Δ lam hlam ⟨a*t,h⟩ ⟨b*t,rfl⟩ else 0

theorem entry_at {n : ℕ} (a b : (rootSystem H).weylGroup)
    (ha : len (a*t) = n+1) (hb : len (b*t) = n) :
    entry H Δ lam hlam a b = scalar H Δ lam hlam ⟨a*t,ha⟩ ⟨b*t,hb⟩ := by
  subst n
  simp [entry, ha]

theorem row_support (a : (rootSystem H).weylGroup) (ha : weylLength H Δ a < weylLength H Δ t) :
    ∃ b, WeylBruhatLE H Δ a b ∧ weylLength H Δ b = weylLength H Δ a+1 ∧ entry H Δ lam hlam a b ≠ 0 := by
  simp only [weylLength_eq_rootWords_length] at ha ⊢
  have hac := RootWords.length_mul_longest (rootSystem H) Δ a
  let n := len (a*t)-1
  have hn : len (a*t) = n+1 := by dsimp [n]; omega
  let x : Layer H Δ (n+1) := ⟨a*t, hn⟩
  obtain ⟨y,hy⟩ := WeakBGGMatrixRelations.exists_nonzero_component H Δ lam hlam n x
  have hsc := mt (scalar_zero_iff H Δ lam hlam x y).mp hy
  have htt : t*t = 1 := by simpa only [RootWords.longest_inv] using inv_mul_cancel t
  have hb : (y.val*t)*t = y.val := by rw [mul_assoc, htt, mul_one]
  have hc := RootWords.length_mul_longest (rootSystem H) Δ y.val
  have hyl := y.property
  refine ⟨y.val*t, ?_, by omega, ?_⟩
  · have hh := reverse_longest_le H Δ (scalar_support H Δ lam hlam x y hsc)
    simpa only [x,mul_assoc,htt,mul_one] using hh
  · have h := entry_at H Δ lam hlam a (y.val*t) hn (by rw [hb]; exact y.property)
    rw [h]; convert hsc using 1 <;> simp [x,hb]

theorem square_relation (a b : (rootSystem H).weylGroup) (hab : WeylBruhatLE H Δ a b)
    (hg : weylLength H Δ b = weylLength H Δ a+2) [Fintype (Mid H Δ a b)] :
    ∑ x : Mid H Δ a b, entry H Δ lam hlam a x * entry H Δ lam hlam x b = 0 := by
  classical
  simp only [weylLength_eq_rootWords_length] at hg
  let n := len (b*t)
  have hbb := RootWords.length_longest (rootSystem H) Δ b
  have hcb : n = len t - len b := RootWords.length_mul_longest _ Δ b
  have ha : len (a*t) = n+2 := by rw [RootWords.length_mul_longest]; omega
  let A : Layer H Δ (n+2) := ⟨a*t,ha⟩
  let B : Layer H Δ n := ⟨b*t,rfl⟩
  letI := Fintype.ofFinite (Layer H Δ (n+1))
  have hmid (x : Mid H Δ a b) : len (x.val*t) = n+1 := by
    have hx := x.property.2.2
    simp only [weylLength_eq_rootWords_length] at hx
    rw [RootWords.length_mul_longest]; omega
  let f (x : Mid H Δ a b) : Layer H Δ (n+1) := ⟨x.val*t,hmid x⟩
  let p (y : Layer H Δ (n+1)) := scalar H Δ lam hlam A y * scalar H Δ lam hlam y B
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
  have htt : t*t = 1 := by simpa only [RootWords.longest_inv] using inv_mul_cancel t
  have full := scalar_square H Δ lam hlam n A B
  have hs : ∑ x : Mid H Δ a b, p (f x) = ∑ y, p y := by
    rw [← Finset.sum_image (f := p) (g := f) (s := Finset.univ) (fun _ _ _ _ h => inj h)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    by_contra hn
    have hy₁ := scalar_support H Δ lam hlam A y (left_ne_zero_of_mul hn)
    have hy₂ := scalar_support H Δ lam hlam y B (right_ne_zero_of_mul hn)
    have h₁ := reverse_longest_le H Δ hy₁
    have h₂ := reverse_longest_le H Δ hy₂
    have hc := RootWords.length_mul_longest (rootSystem H) Δ y.val
    have hyl := y.property
    let hx : Mid H Δ a b := ⟨y.val*t, by simpa [A,mul_assoc,htt] using h₁,
      by simpa [B,mul_assoc,htt] using h₂, by rw [weylLength_eq_rootWords_length,weylLength_eq_rootWords_length]; omega⟩
    exact hy (Finset.mem_image.mpr ⟨hx, Finset.mem_univ _, Subtype.ext (by
      change y.val * t * t = y.val
      rw [mul_assoc,htt,mul_one])⟩)
  calc
    _ = ∑ x : Mid H Δ a b, p (f x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [entry_at H Δ lam hlam a x.val ha (hmid x), entry_at H Δ lam hlam x.val b (hmid x) rfl]
    _ = _ := hs.trans full

theorem actual_cover_nonzero {n : ℕ} (w : Layer H Δ (n+1)) (v : Layer H Δ n)
    (h : WeylBruhatLE H Δ v.val w.val) : component H Δ lam hlam w v ≠ 0 := by
  have htt : t*t = 1 := by simpa only [RootWords.longest_inv] using inv_mul_cancel t
  have hh := reverse_longest_le H Δ h
  have hg : weylLength H Δ (v.val*t) = weylLength H Δ (w.val*t)+1 := by
    simp only [weylLength_eq_rootWords_length, RootWords.length_mul_longest, w.property,v.property]
    have hb := RootWords.length_longest (rootSystem H) Δ w.val
    rw [w.property] at hb
    omega
  have hn := nonzero_all_covers H Δ (entry H Δ lam hlam) (row_support H Δ lam hlam)
    (fun a b hab hg _ => square_relation H Δ lam hlam a b hab hg) hh hg
  apply mt (scalar_zero_iff H Δ lam hlam w v).mpr
  have hw : len ((w.val*t)*t) = n+1 := by simpa only [mul_assoc,htt,mul_one] using w.property
  have hv : len ((v.val*t)*t) = n := by simpa only [mul_assoc,htt,mul_one] using v.property
  rw [entry_at H Δ lam hlam _ _ hw hv] at hn
  simpa only [mul_assoc,htt,mul_one] using hn

end BGG.Verma.WeakBGGCoverNonzero
