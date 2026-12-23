import BGG.Center.CartanCoefficient

/-! The left-Cartan-coefficient version of Humphreys 5.9(a). -/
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

/-- Actual Cartan commutators preserve the included negative enveloping algebra. -/
theorem cartan_commutator_negative (h : H) (u : UN) :
    ∃ v : UN, UniversalEnvelopingAlgebra.ι K (h:L) * envelopingMap (nNeg H Δ).incl u -
      envelopingMap (nNeg H Δ).incl u * UniversalEnvelopingAlgebra.ι K (h:L) =
        envelopingMap (nNeg H Δ).incl v := by
  induction u using BGG.enveloping_induction with
  | hscalar c =>
    refine ⟨0,?_⟩
    rw [AlgHom.commutes,map_zero]
    exact sub_eq_zero.mpr (Algebra.commutes c (UniversalEnvelopingAlgebra.ι K (h:L))).symm
  | hlie y =>
    have hy := BGG.Lie.Triangular.cartan_lie_nNeg (generatorBasis H Δ) h.property y.property
    refine ⟨UniversalEnvelopingAlgebra.ι K (⟨⁅(h:L),(y:L)⁆,hy⟩ : nNeg H Δ),?_⟩
    simp only [envelopingMap_iota, LieSubalgebra.coe_incl]
    exact ((UniversalEnvelopingAlgebra.ι K).map_lie (h:L) (y:L)).symm
  | hmul u v hu hv =>
    obtain ⟨u',hu'⟩ := hu
    obtain ⟨v',hv'⟩ := hv
    refine ⟨u'*v+u*v',?_⟩
    rw [map_add,map_mul,map_mul,map_mul,←hu',←hv']
    noncomm_ring
  | hadd u v hu hv =>
    obtain ⟨u',hu'⟩ := hu
    obtain ⟨v',hv'⟩ := hv
    refine ⟨u'+v',?_⟩
    rw [map_add,map_add,←hu',←hv']
    noncomm_ring

/-- PBW expressions with bounded Cartan coefficients written on the left. -/
def leftCartanCoefficientSpan (d : ℕ) : Submodule K U :=
  Submodule.span K {z | ∃ (h : UH) (u : UN), h ∈ wordFiltration (cartanBasis H Δ) d ∧
    z = envelopingMap H.incl h * envelopingMap (nNeg H Δ).incl u}

/-- The left coefficient space modulo the actual positive-relation ideal. -/
def leftCartanCoefficientFiltration (d : ℕ) : Submodule K U :=
  leftCartanCoefficientSpan H Δ d ⊔ (positiveRelationIdeal H Δ).restrictScalars K

/-- Negative elements have constant left Cartan coefficient. -/
theorem negative_mem_leftCoefficient (u : UN) :
    envelopingMap (nNeg H Δ).incl u ∈ leftCartanCoefficientSpan H Δ 1 := by
  exact Submodule.subset_span ⟨1,u,one_mem_wordFiltration _ _,by rw [map_one,one_mul]⟩

/-- A Cartan generator on the left has coefficient degree at most one. -/
theorem cartan_iota_mul_negative_mem_left (h : H) (u : UN) :
    UniversalEnvelopingAlgebra.ι K (h:L) * envelopingMap (nNeg H Δ).incl u ∈
      leftCartanCoefficientSpan H Δ 1 := by
  exact Submodule.subset_span ⟨UniversalEnvelopingAlgebra.ι K h,u,
    iota_mem_wordFiltration (cartanBasis H Δ) h, by rw [envelopingMap_iota]; rfl⟩

/-- Moving one Cartan generator to the left adds only a negative enveloping term. -/
theorem negative_mul_cartan_iota_mem_left (h : H) (u : UN) :
    envelopingMap (nNeg H Δ).incl u * UniversalEnvelopingAlgebra.ι K (h:L) ∈
      leftCartanCoefficientSpan H Δ 1 := by
  obtain ⟨v,hv⟩ := cartan_commutator_negative H Δ h u
  have he : envelopingMap (nNeg H Δ).incl u * UniversalEnvelopingAlgebra.ι K (h:L) =
      UniversalEnvelopingAlgebra.ι K (h:L) * envelopingMap (nNeg H Δ).incl u -
        envelopingMap (nNeg H Δ).incl v := by rw [←hv]; noncomm_ring
  rw [he]
  exact (leftCartanCoefficientSpan H Δ 1).sub_mem
    (cartan_iota_mul_negative_mem_left H Δ h u) (negative_mem_leftCoefficient H Δ v)

/-- All right Cartan coefficients of degree at most one can be moved to the left. -/
theorem negative_mul_cartan_degree_one_mem_left (u : UN) (h : UH)
    (hh : h ∈ wordFiltration (cartanBasis H Δ) 1) :
    envelopingMap (nNeg H Δ).incl u * envelopingMap H.incl h ∈
      leftCartanCoefficientSpan H Δ 1 := by
  induction hh using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨w,hw,rfl⟩ := hh
    cases w with
    | nil => simpa only [word_nil,map_one,mul_one] using negative_mem_leftCoefficient H Δ u
    | cons i w =>
      have hw0 : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hw))
      subst w
      simpa only [word_cons,word_nil,mul_one,envelopingMap_iota,LieSubalgebra.coe_incl] using
        negative_mul_cartan_iota_mem_left H Δ (cartanBasis H Δ i) u
  | zero => simpa only [map_zero,mul_zero] using (leftCartanCoefficientSpan H Δ 1).zero_mem
  | add x y hx hy ihx ihy => simpa only [map_add,mul_add] using (leftCartanCoefficientSpan H Δ 1).add_mem ihx ihy
  | smul c x hx ih =>
    simpa only [map_smul,Algebra.mul_smul_comm] using (leftCartanCoefficientSpan H Δ 1).smul_mem c ih

/-- The previously proved right coefficient bound implies the book's left coefficient bound. -/
theorem degree_one_coefficientFiltration_le_left :
    cartanCoefficientFiltration H Δ 1 ≤ leftCartanCoefficientFiltration H Δ 1 := by
  apply sup_le _ le_sup_right
  apply Submodule.span_le.mpr
  rintro z ⟨u,h,hh,rfl⟩
  exact Submodule.mem_sup_left (negative_mul_cartan_degree_one_mem_left H Δ u h hh)

/-- Humphreys 5.9(a) with the Cartan polynomial coefficients on the left as in the book. -/
theorem iota_mul_negative_mem_left (x : L) (u : UN) :
    UniversalEnvelopingAlgebra.ι K x * envelopingMap (nNeg H Δ).incl u ∈
      leftCartanCoefficientFiltration H Δ 1 :=
  degree_one_coefficientFiltration_le_left H Δ (iota_mul_negative_mem H Δ x u)

end BGG.Center
