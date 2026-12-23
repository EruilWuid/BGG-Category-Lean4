import BGG.Center.RootProjectionBounds

/-! The top possible Cartan degree of an even word requires cancellation
of every signed root count. The proof uses only the product relations in U(g). -/
set_option Elab.async false
noncomputable section
namespace BGG.Center.RootProduct
open BGG.PBW BGG.Enveloping
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
local notation "ι" => UniversalEnvelopingAlgebra.ι K
local notation "π" => harishChandraProjection H Δ
local notation "F" => wordFiltration (cartanBasis H Δ)


variable (f : (H →ₗ[K] K) → ℤ) (hf : ∀ χ, f (-χ) = -f χ)

private def Shorter (m : ℕ) : Prop :=
  ∀ w : List (Letter H), w.length < m → ∀ d : ℕ, w.length ≤ 2*d+2 →
    (w.length = 2*d+2 → charge f w ≠ 0) → π (product w) ∈ F d

include hf in
private theorem bracket_bound (x y : Letter H) (u v : List (Letter H)) {d m : ℕ}
    (ih : Shorter Δ f m) (hm : u.length + 2 + v.length = m) (hl : m ≤ 2*d+2)
    (hc : m = 2*d+2 → charge f u + f x.wt + f y.wt + charge f v ≠ 0) :
    π (product u * ι ⁅x.val,y.val⁆ * product v) ∈ F d := by
  by_cases he : x.wt + y.wt = 0
  · have hy : f y.wt = -f x.wt := by rw [eq_neg_of_add_eq_zero_right he,hf]
    cases d with
    | zero =>
      have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
      have hv : v = [] := List.length_eq_zero_iff.mp (by omega)
      exact (hc (by omega) (by rw [hu,hv,charge_nil,hy]; omega)).elim
    | succ k =>
      apply insert_cartan_bound Δ u v ⟨_,bracket_mem_cartan x y he⟩
      refine ih (u++v) (by rw [List.length_append]; omega) k ?_ ?_
      · rw [List.length_append]; omega
      · rw [List.length_append,charge_append]; omega
  · have ha := ih (u ++ bracketLetter x y he :: v)
      (by rw [List.length_append,List.length_cons]; omega) d
      (by rw [List.length_append,List.length_cons]; omega)
      (by rw [List.length_append,List.length_cons]; omega)
    rw [product_append,product_cons,← mul_assoc] at ha
    exact ha

include hf in
private theorem move_positive (x : Letter H) (hx : x.val ∈ nPos H Δ)
    (u v : List (Letter H)) {d m : ℕ} (ih : Shorter Δ f m)
    (hm : u.length + 1 + v.length = m) (hl : m ≤ 2*d+2)
    (hc : m = 2*d+2 → charge f u + f x.wt + charge f v ≠ 0) :
    π (product u * ι x.val * product v) ∈ F d := by
  induction v generalizing u with
  | nil =>
    rw [product_nil,mul_one,projection_positive Δ x hx]
    exact Submodule.zero_mem _
  | cons y v hv =>
    rw [List.length_cons] at hm
    rw [charge_cons] at hc
    have ha := hv (u++[y]) (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by simp only [charge_append,charge_cons,charge_nil]; omega)
    rw [product_append,product_cons,product_nil,mul_one] at ha
    have hb := bracket_bound Δ f hf x y u v ih (by omega) hl (by omega)
    have he : product u * ι x.val * product (y::v) =
        product u * ι y.val * ι x.val * product v +
        product u * ι ⁅x.val,y.val⁆ * product v := by
      rw [product_cons,← mul_assoc,mul_assoc (product u) (ι x.val),
        interchange x.val y.val,mul_add,add_mul,← mul_assoc]
    rw [he,map_add]
    exact (F d).add_mem ha hb

include hf in
/-- For an even word of length 2d+2 a nonzero odd count forces the Cartan
projection down to degree d. All shorter words have this bound as well. -/
theorem projection_bound (w : List (Letter H)) (d : ℕ) (hl : w.length ≤ 2*d+2)
    (hc : w.length = 2*d+2 → charge f w ≠ 0) : π (product w) ∈ F d := by
  suffices ht : ∀ m : ℕ, Shorter Δ f m from ht (w.length+1) w (by omega) d hl hc
  intro m
  induction m with
  | zero => exact fun u hu => (Nat.not_lt_zero _ hu).elim
  | succ m ih =>
    intro u hu k hk hq
    by_cases hm : u.length < m
    · exact ih u hm k hk hq
    cases u with
    | nil =>
      rw [product_nil,harishChandraProjection_one]
      exact one_mem_wordFiltration _ _
    | cons x v =>
      obtain ⟨p,hp,hpos,hproj⟩ := positive_part Δ x
      simp only [List.length_cons,charge_cons] at hu hm hk hq
      rw [product_cons,hproj,← one_mul (ι p.val),← product_nil (H := H)]
      apply move_positive Δ f hf p hpos [] v ih
      · simp only [List.length_nil]; omega
      · omega
      · rw [charge_nil,hp]; omega

end BGG.Center.RootProduct
