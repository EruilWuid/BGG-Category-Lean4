import BGG.Verma.ResolutionSquare

/-! Index the entries of any BGG differential by increasing Bruhat edges.
The indexing is reversed by the longest element. -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma.ResolutionMaps
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open WeakBGGCanonicalBiproduct WeakBGGScalarMatrix BGG.Weight
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "len" => RootWords.length (rootSystem H) Δ
local notation "ℓ" => weylLength H Δ
local notation "w₀" => RootWords.longest (rootSystem H) Δ
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
open BGG.Weight.WeylBruhatGauge
variable (D : Differentials H Δ lam) (hD : ExactAbove H Δ lam D)


def edge (a b : (rootSystem H).weylGroup) : K :=
  if h : len (a*w₀) = len (b*w₀)+1 then
    coefficient H Δ lam hlam D ⟨a*w₀,h⟩ ⟨b*w₀,rfl⟩ else 0

theorem edge_at {n : ℕ} (a b : (rootSystem H).weylGroup)
    (ha : len (a*w₀) = n+1) (hb : len (b*w₀) = n) :
    edge H Δ lam hlam D a b = coefficient H Δ lam hlam D ⟨a*w₀,ha⟩ ⟨b*w₀,hb⟩ := by
  subst n
  simp [edge, ha]

include hD in
theorem row_support (a : (rootSystem H).weylGroup) (ha : weylLength H Δ a < weylLength H Δ w₀) :
    ∃ b, WeylBruhatLE H Δ a b ∧ weylLength H Δ b = weylLength H Δ a+1 ∧ edge H Δ lam hlam D a b ≠ 0 := by
  simp only [weylLength_eq_rootWords_length] at ha ⊢
  have hac := RootWords.length_mul_longest (rootSystem H) Δ a
  let n := len (a*w₀)-1
  have hn : len (a*w₀) = n+1 := by dsimp [n]; omega
  let x : Layer H Δ (n+1) := ⟨a*w₀, hn⟩
  obtain ⟨y,hy⟩ := exists_nonzero_part H Δ lam hlam D hD n x
  have hsc := mt (coefficient_zero_iff H Δ lam hlam D x y).mp hy
  have htt : w₀*w₀ = 1 := by simpa only [RootWords.longest_inv] using inv_mul_cancel w₀
  have hb : (y.val*w₀)*w₀ = y.val := by rw [mul_assoc, htt, mul_one]
  have hc := RootWords.length_mul_longest (rootSystem H) Δ y.val
  have hyl := y.property
  refine ⟨y.val*w₀, ?_, by omega, ?_⟩
  · have hh := reverse_longest_le H Δ (coefficient_support H Δ lam hlam D x y hsc)
    simpa only [x,mul_assoc,htt,mul_one] using hh
  · have h := edge_at H Δ lam hlam D a (y.val*w₀) hn (by rw [hb]; exact y.property)
    rw [h]; convert hsc using 1; simp [x,hb]

include hD in
theorem square_relation (a b : (rootSystem H).weylGroup) (_hab : WeylBruhatLE H Δ a b)
    (hg : weylLength H Δ b = weylLength H Δ a+2) [Fintype (Mid H Δ a b)] :
    ∑ x : Mid H Δ a b, edge H Δ lam hlam D a x * edge H Δ lam hlam D x b = 0 := by
  classical
  simp only [weylLength_eq_rootWords_length] at hg
  let n := len (b*w₀)
  have hbb := RootWords.length_longest (rootSystem H) Δ b
  have hcb : n = len w₀ - len b := RootWords.length_mul_longest _ Δ b
  have ha : len (a*w₀) = n+2 := by rw [RootWords.length_mul_longest]; omega
  let A : Layer H Δ (n+2) := ⟨a*w₀,ha⟩
  let B : Layer H Δ n := ⟨b*w₀,rfl⟩
  let := Fintype.ofFinite (Layer H Δ (n+1))
  have hmid (x : Mid H Δ a b) : len (x.val*w₀) = n+1 := by
    have hx := x.property.2.2
    simp only [weylLength_eq_rootWords_length] at hx
    rw [RootWords.length_mul_longest]; omega
  let f (x : Mid H Δ a b) : Layer H Δ (n+1) := ⟨x.val*w₀,hmid x⟩
  let p (y : Layer H Δ (n+1)) := coefficient H Δ lam hlam D A y * coefficient H Δ lam hlam D y B
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
  have htt : w₀*w₀ = 1 := by simpa only [RootWords.longest_inv] using inv_mul_cancel w₀
  have full := coefficient_square H Δ lam hlam D hD n A B
  have hs : ∑ x : Mid H Δ a b, p (f x) = ∑ y, p y := by
    rw [← Finset.sum_image (f := p) (g := f) (s := Finset.univ) (fun _ _ _ _ h => inj h)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    by_contra hn
    have hy₁ := coefficient_support H Δ lam hlam D A y (left_ne_zero_of_mul hn)
    have hy₂ := coefficient_support H Δ lam hlam D y B (right_ne_zero_of_mul hn)
    have h₁ := reverse_longest_le H Δ hy₁
    have h₂ := reverse_longest_le H Δ hy₂
    have hc := RootWords.length_mul_longest (rootSystem H) Δ y.val
    have hyl := y.property
    let hx : Mid H Δ a b := ⟨y.val*w₀, by simpa [A,mul_assoc,htt] using h₁,
      by simpa [B,mul_assoc,htt] using h₂, by rw [weylLength_eq_rootWords_length,weylLength_eq_rootWords_length]; omega⟩
    exact hy (Finset.mem_image.mpr ⟨hx, Finset.mem_univ _, Subtype.ext (by
      change y.val * w₀ * w₀ = y.val
      rw [mul_assoc,htt,mul_one])⟩)
  calc
    _ = ∑ x : Mid H Δ a b, p (f x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [edge_at H Δ lam hlam D a x.val ha (hmid x), edge_at H Δ lam hlam D x.val b (hmid x) rfl]
    _ = _ := hs.trans full

theorem edge_at_layer {n : ℕ} (w : Layer H Δ (n+1)) (v : Layer H Δ n) :
    edge H Δ lam hlam D (w.val*w₀) (v.val*w₀) = coefficient H Δ lam hlam D w v := by
  have ht : w₀*w₀ = 1 := by simpa only [RootWords.longest_inv] using inv_mul_cancel (w₀)
  have hw : len ((w.val*w₀)*w₀) = n+1 := by simpa only [mul_assoc,ht,mul_one] using w.property
  have hv : len ((v.val*w₀)*w₀) = n := by simpa only [mul_assoc,ht,mul_one] using v.property
  rw [edge_at H Δ lam hlam D _ _ hw hv]
  simp only [mul_assoc,ht,mul_one]

theorem edge_ext (E : Differentials H Δ lam)
    (he : edge H Δ lam hlam D = edge H Δ lam hlam E) : D = E := by
  apply coefficient_ext H Δ lam hlam
  intro n w v
  rw [← edge_at_layer,← edge_at_layer,he]

theorem cover_of_edge_ne {a b : W} (hne : edge H Δ lam hlam D a b ≠ 0) :
    Cover H Δ a b := by
  by_cases h : len (a*w₀) = len (b*w₀) + 1
  · rw [edge_at H Δ lam hlam D a b h rfl] at hne
    have hle := coefficient_support H Δ lam hlam D _ _ hne
    refine ⟨(reverse_longest_iff H Δ a b).mp hle,?_⟩
    rw [weylLength_eq_rootWords_length,weylLength_eq_rootWords_length]
    rw [RootWords.length_mul_longest,RootWords.length_mul_longest] at h
    have hb := RootWords.length_longest (rootSystem H) Δ b
    omega
  · exact (hne (by simp only [edge,dite_eq_right h])).elim

end BGG.Verma.ResolutionMaps
