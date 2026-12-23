import BGG.Center.CartanCoefficient
import BGG.Center.TransposeProjection

/-! Cartan coefficient filtration under the full enveloping action and the sharp
minimum-word-length bound for actual Shapovalov matrix coefficients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Center
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW BGG.Enveloping
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "UH" => UniversalEnvelopingAlgebra K H

/-- Cartan generators normalize the positive-relation left ideal on the right. -/
theorem positiveRelationIdeal_mul_cartan_iota (h : H) {z : U}
    (hz : z ∈ positiveRelationIdeal H Δ) :
    z * UniversalEnvelopingAlgebra.ι K (h:L) ∈ positiveRelationIdeal H Δ := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,rfl⟩ := hz
    have hx : ⁅(x:L),(h:L)⁆ ∈ nPos H Δ := by
      rw [← lie_skew]
      exact (nPos H Δ).neg_mem
        (BGG.Lie.Triangular.cartan_lie_nPos (generatorBasis H Δ) h.property x.property)
    have he := (UniversalEnvelopingAlgebra.ι K).map_lie (x:L) (h:L)
    change UniversalEnvelopingAlgebra.ι K ⁅(x:L),(h:L)⁆ =
      UniversalEnvelopingAlgebra.ι K (x:L) * UniversalEnvelopingAlgebra.ι K (h:L) -
      UniversalEnvelopingAlgebra.ι K (h:L) * UniversalEnvelopingAlgebra.ι K (x:L) at he
    have hid : UniversalEnvelopingAlgebra.ι K (x:L) * UniversalEnvelopingAlgebra.ι K (h:L) =
        UniversalEnvelopingAlgebra.ι K (h:L) * UniversalEnvelopingAlgebra.ι K (x:L) +
          UniversalEnvelopingAlgebra.ι K ⁅(x:L),(h:L)⁆ := by rw [he]; abel
    rw [hid]
    exact (positiveRelationIdeal H Δ).add_mem
      ((positiveRelationIdeal H Δ).smul_mem _ (positive_iota_mem_relationIdeal H Δ x))
      (positive_iota_mem_relationIdeal H Δ ⟨_,hx⟩)
  | zero => simp
  | add a b _ _ ha hb => simpa only [add_mul] using (positiveRelationIdeal H Δ).add_mem ha hb
  | smul a z _ hz => simpa only [smul_eq_mul, mul_assoc] using (positiveRelationIdeal H Δ).smul_mem a hz

/-- The same ideal is right-stable under the entire Cartan enveloping algebra. -/
theorem positiveRelationIdeal_mul_cartan (h : UH) {z : U}
    (hz : z ∈ positiveRelationIdeal H Δ) :
    z * envelopingMap H.incl h ∈ positiveRelationIdeal H Δ := by
  induction h using BGG.enveloping_induction generalizing z with
  | hscalar c =>
    rw [AlgHom.commutes, ← Algebra.commutes c z]
    exact (positiveRelationIdeal H Δ).smul_mem _ hz
  | hlie h =>
    rw [envelopingMap_iota, LieSubalgebra.coe_incl]
    exact positiveRelationIdeal_mul_cartan_iota H Δ h hz
  | hmul a b ha hb =>
    rw [map_mul, ← mul_assoc]
    exact hb (ha hz)
  | hadd a b ha hb =>
    rw [map_add, mul_add]
    exact (positiveRelationIdeal H Δ).add_mem (ha hz) (hb hz)

/-- Right multiplication by a bounded Cartan polynomial adds its degree. -/
theorem coefficientFiltration_mul_cartan {d j : ℕ} {z : U} {h : UH}
    (hz : z ∈ cartanCoefficientFiltration H Δ d)
    (hh : h ∈ wordFiltration (cartanBasis H Δ) j) :
    z * envelopingMap H.incl h ∈ cartanCoefficientFiltration H Δ (d+j) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  clear hz
  rw [add_mul]
  apply (cartanCoefficientFiltration H Δ (d+j)).add_mem
  · induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨u,c,hc,rfl⟩ := ha
      simpa only [map_mul, mul_assoc] using
        coefficient_product_mem H Δ (d+j) u (c*h) (mul_mem_wordFiltration (cartanBasis H Δ) hc hh)
    | zero => simp
    | add a b _ _ ha hb => simpa only [add_mul] using (cartanCoefficientFiltration H Δ (d+j)).add_mem ha hb
    | smul r a _ ha => simpa only [smul_mul_assoc] using (cartanCoefficientFiltration H Δ (d+j)).smul_mem r ha
  · exact relationIdeal_le_coefficientFiltration H Δ (d+j) (positiveRelationIdeal_mul_cartan H Δ h hb)

/-- Any Lie generator raises Cartan coefficient degree by at most one. -/
theorem iota_mul_coefficientFiltration (d : ℕ) (x : L) {z : U}
    (hz : z ∈ cartanCoefficientFiltration H Δ d) :
    UniversalEnvelopingAlgebra.ι K x * z ∈ cartanCoefficientFiltration H Δ (d+1) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  clear hz
  rw [mul_add]
  apply (cartanCoefficientFiltration H Δ (d+1)).add_mem
  · induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨u,h,hh,rfl⟩ := ha
      simpa only [mul_assoc, Nat.add_comm 1 d] using
        coefficientFiltration_mul_cartan H Δ (iota_mul_negative_mem H Δ x u) hh
    | zero => simp
    | add a b _ _ ha hb => simpa only [mul_add] using (cartanCoefficientFiltration H Δ (d+1)).add_mem ha hb
    | smul r a _ ha => simpa only [mul_smul_comm] using (cartanCoefficientFiltration H Δ (d+1)).smul_mem r ha
  · exact relationIdeal_le_coefficientFiltration H Δ (d+1)
      ((positiveRelationIdeal H Δ).smul_mem (UniversalEnvelopingAlgebra.ι K x) hb)

/-- A word of length m raises Cartan coefficient degree by at most m. -/
theorem word_mul_coefficientFiltration {I : Type*} (b : Basis I K L) (w : List I)
    (d : ℕ) {z : U} (hz : z ∈ cartanCoefficientFiltration H Δ d) :
    word b w * z ∈ cartanCoefficientFiltration H Δ (d+w.length) := by
  induction w with
  | nil => simpa only [word_nil, one_mul, List.length_nil, add_zero] using hz
  | cons i w ih =>
    rw [word_cons, mul_assoc]
    simpa only [List.length_cons, Nat.add_assoc] using iota_mul_coefficientFiltration H Δ _ (b i) ih

/-- The Cartan projection sends bounded universal coefficients to the same word-degree piece. -/
theorem projection_coefficientFiltration (d : ℕ) {z : U}
    (hz : z ∈ cartanCoefficientFiltration H Δ d) :
    harishChandraProjection H Δ z ∈ wordFiltration (cartanBasis H Δ) d := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  clear hz
  rw [map_add]
  apply (wordFiltration (cartanBasis H Δ) d).add_mem
  · induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨u,h,hh,rfl⟩ := ha
      have he := harishChandraProjection_triangular H Δ u h 1
      simp only [map_one, mul_one, one_smul] at he
      rw [he]
      exact (wordFiltration (cartanBasis H Δ) d).smul_mem _ hh
    | zero => simp
    | add a b _ _ ha hb => simpa only [map_add] using (wordFiltration (cartanBasis H Δ) d).add_mem ha hb
    | smul r a _ ha => simpa only [map_smul] using (wordFiltration (cartanBasis H Δ) d).smul_mem r ha
  · have he := positiveRelationIdeal_projection_zero H Δ hb 1
    rw [one_mul] at he
    rw [he]
    exact Submodule.zero_mem _

/-- The degree bound depends only on the left factor, regardless of negative-word length. -/
theorem projection_mul_negative_degree {I : Type*} (b : Basis I K L) (d : ℕ)
    {a : U} (ha : a ∈ wordFiltration b d) (u : UN) :
    harishChandraProjection H Δ (a * envelopingMap (nNeg H Δ).incl u) ∈
      wordFiltration (cartanBasis H Δ) d := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w,hw,rfl⟩ := ha
    apply projection_coefficientFiltration H Δ d
    exact cartanCoefficientFiltration_mono H Δ hw
      (by simpa only [zero_add] using (word_mul_coefficientFiltration H Δ b w 0
        (negative_mem_coefficientFiltration H Δ 0 u)))
  | zero => simp
  | add a b _ _ ha hb => simpa only [add_mul, map_add] using (wordFiltration (cartanBasis H Δ) d).add_mem ha hb
  | smul r a _ ha => simpa only [smul_mul_assoc, map_smul] using (wordFiltration (cartanBasis H Δ) d).smul_mem r ha

/-- Transposing an included negative word preserves its length bound in U(g). -/
theorem transpose_negative_word_mem {I J : Type*} (b : Basis I K L)
    (c : Basis J K (nNeg H Δ)) (τ : BGG.LieAntiInvolution K L) (w : List J) :
    MulOpposite.unop (τ.envelopingHom (envelopingMap (nNeg H Δ).incl (word c w))) ∈
      wordFiltration b w.length := by
  induction w with
  | nil => simpa only [word_nil, map_one, MulOpposite.unop_one, List.length_nil] using one_mem_wordFiltration b 0
  | cons i w ih =>
    simp only [word_cons, map_mul, envelopingMap_iota, LieSubalgebra.coe_incl,
      MulOpposite.unop_mul, τ.envelopingHom_ι, MulOpposite.unop_op, List.length_cons]
    exact mul_mem_wordFiltration b ih (iota_mem_wordFiltration b _)

variable [IsAlgClosed K]

/-- Humphreys 5.9(b): the actual coefficient degree is bounded by the shorter negative word. -/
theorem shapovalov_coefficient_totalDegree
    (u v : List (Fin (finrank K (nNeg H Δ)))) :
    (cartanPolynomial H Δ
      (BGG.Shapovalov.universalPairing H Δ (negativeWord H Δ u) (negativeWord H Δ v))).totalDegree ≤
        min u.length v.length := by
  have hleft (u v : List (Fin (finrank K (nNeg H Δ)))) :
      (cartanPolynomial H Δ
        (BGG.Shapovalov.universalPairing H Δ (negativeWord H Δ u) (negativeWord H Δ v))).totalDegree ≤ u.length := by
    apply cartanPolynomial_totalDegree_le H Δ (cartanBasis H Δ) u.length
    exact projection_mul_negative_degree H Δ (Module.finBasis K L) u.length
      (transpose_negative_word_mem H Δ (Module.finBasis K L) (negativeRootBasis H Δ)
        (BGG.Chevalley.rootAntiInvolution H Δ) u) (word (negativeRootBasis H Δ) v)
  apply le_min (hleft u v)
  rw [BGG.Shapovalov.universalPairing_symmetric]
  exact hleft v u

end BGG.Center
