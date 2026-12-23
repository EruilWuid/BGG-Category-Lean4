import BGG.Center.DotOrbit
import BGG.Weight.RationalRootCoordinates
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.Tactic

/-! Rational Weyl-invariant positive geometry via a normalized sum of coordinate dot products. -/
noncomputable section
namespace BGG.Weight.RationalWeylInvariantForm
open Module
open scoped BigOperators Classical

section Average
variable {G V I : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℚ V] [Fintype I]
    (ρ : Representation ℚ G V) (b : Basis I ℚ V)

/-- Average of the basis dot product transported by the group representation. -/
def average : LinearMap.BilinForm ℚ V :=
  (Fintype.card G : ℚ)⁻¹ • ∑ g : G, ∑ i : I,
    ((b.coord i).comp (ρ g)).smulRight ((b.coord i).comp (ρ g))

theorem average_apply (x y : V) :
    average ρ b x y = (Fintype.card G : ℚ)⁻¹ *
      ∑ g : G, ∑ i : I, b.repr (ρ g x) i * b.repr (ρ g y) i := by
  simp [average,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
    Basis.coord_apply,smul_eq_mul]

theorem average_symm : (average ρ b).IsSymm := by
  constructor
  intro x y
  rw [average_apply,average_apply]
  congr 1
  apply Finset.sum_congr rfl; intro g _
  apply Finset.sum_congr rfl; intro i _
  exact mul_comm _ _

theorem average_pos {x : V} (hx : x ≠ 0) : 0 < average ρ b x x := by
  rw [average_apply]
  apply mul_pos (inv_pos.mpr (by exact_mod_cast Fintype.card_pos (α := G)))
  apply Finset.sum_pos' (fun g _ => Finset.sum_nonneg (fun i _ => mul_self_nonneg _))
  refine ⟨1,Finset.mem_univ _,?_⟩
  have hi : ∃ i, b.repr x i ≠ 0 := by
    by_contra! h
    exact hx (b.repr.injective (by ext i; simpa using h i))
  obtain ⟨i,hi⟩ := hi
  apply Finset.sum_pos' (fun k _ => mul_self_nonneg _)
  refine ⟨i,Finset.mem_univ _,?_⟩
  simpa using mul_self_pos.mpr hi

theorem average_invariant (g : G) (x y : V) : average ρ b (ρ g x) (ρ g y) = average ρ b x y := by
  rw [average_apply,average_apply]
  congr 1
  let f := fun k : G => ∑ i : I, b.repr (ρ k x) i * b.repr (ρ k y) i
  have he : (∑ k : G, f (k * g)) = ∑ k : G, f k := Equiv.sum_comp (Equiv.mulRight g) f
  simpa only [f,map_mul,Module.End.mul_apply] using he
end Average

section Weyl
variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N) [P.IsRootSystem] (B : P.Base)
local instance automorphismsFinite : Finite P.Aut := Center.rootAutomorphism_finite P
local instance weylFintype : Fintype P.weylGroup := Fintype.ofFinite _

/-- The averaged form on the actual rational root space with the base's simple-root coordinates. -/
def form : LinearMap.BilinForm ℚ M := average P.weylGroupRootRep B.toWeightBasis

theorem form_pos {x : M} (hx : x ≠ 0) : 0 < form P B x x :=
  average_pos P.weylGroupRootRep B.toWeightBasis hx

theorem form_invariant (g : P.weylGroup) (x y : M) :
    form P B (g • x) (g • y) = form P B x y :=
  average_invariant P.weylGroupRootRep B.toWeightBasis g x y

/-- The averaged rational form as a native invariant form of the actual root pairing. -/
def invariantForm : P.InvariantForm where
  form := form P B
  symm := by
    apply LinearMap.BilinForm.isSymm_iff.mp
    exact average_symm P.weylGroupRootRep B.toWeightBasis
  ne_zero i := (form_pos P B (P.ne_zero i)).ne'
  isOrthogonal_reflection i x y := form_invariant P B (RootPairing.weylGroup.ofIdx P i) x y

/-- Coroot evaluation is twice the pairing against the root divided by its squared norm. -/
theorem form_root (i : ι) (x : M) :
    form P B x (P.root i) = (1/2 : ℚ) * P.coroot' i x * form P B (P.root i) (P.root i) := by
  have h := (invariantForm P B).isOrthogonal_reflection i x (P.root i)
  change form P B (P.reflection i x) (P.reflection i (P.root i)) = form P B x (P.root i) at h
  rw [P.reflection_apply_self, P.reflection_apply, LinearMap.map_sub₂,LinearMap.map_smul₂,
    map_neg,map_neg,smul_eq_mul] at h
  linarith

/-- A displacement has strictly positive pairing against a root precisely on its positive side. -/
theorem form_root_pos_iff (i : ι) (x : M) : 0 < form P B x (P.root i) ↔ 0 < P.coroot' i x := by
  rw [form_root, mul_pos_iff_of_pos_right (form_pos P B (P.ne_zero i)),
    mul_pos_iff_of_pos_left (by norm_num : (0:ℚ) < 1/2)]
end Weyl
end BGG.Weight.RationalWeylInvariantForm
