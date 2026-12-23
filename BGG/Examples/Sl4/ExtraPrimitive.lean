import BGG.Examples.Sl4.PrimitiveWord
import BGG.CategoryO.HighestWeight

/-! The primitive word is nonzero modulo the middle Verma image and
has zero image in the simple head. -/
set_option Elab.async false
noncomputable section
namespace BGG.Examples.Sl4.Singular
open Module LieAlgebra LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.Weight
open scoped Classical
local notation "Δ" => standardBase
local notation "Φ" => rootSystem cartan
local notation "ρ" => Center.rho cartan standardBase
local notation "Wt" => cartan →ₗ[ℂ] ℂ
local notation "aₛ" => simpleRoot
local notation "dot" => Center.dotAction cartan standardBase
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open BGG.Verma
attribute [local instance] Verma.lieRingModule Verma.lieModule
local notation "G" => generatorBasis cartan standardBase
local notation "U" => UniversalEnvelopingAlgebra ℂ Algebra
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "M" => Space cartan standardBase
local notation "v" => generator cartan standardBase
local notation "J" => simpleLabel
local notation "eₛ" => fun i : Fin 3 => LieAlgebra.Basis.e (generatorBasis cartan standardBase) (simpleLabel i)
local notation "fₛ" => fun i : Fin 3 => LieAlgebra.Basis.f (generatorBasis cartan standardBase) (simpleLabel i)
local notation "hₛ" => fun i : Fin 3 => LieAlgebra.Basis.h' (generatorBasis cartan standardBase) (simpleLabel i)


def low : Wt := lam - aₛ 0 - aₛ 1 - aₛ 2

theorem primitive_weight (t : cartan) :
    ⁅(t:Algebra),primitive⁆ = low t • primitive := by
  rw [primitive,lie_sub,triple_weight,triple_weight,low]
  simp only [LinearMap.sub_apply,smul_sub]
  rw [show lam t - aₛ 2 t - aₛ 1 t - aₛ 0 t = lam t - aₛ 0 t - aₛ 1 t - aₛ 2 t by abel]

theorem low_left : low ((hₛ) 0) = -2 := by
  simp only [low,LinearMap.sub_apply]
  rw [lam_coordinates,show (G).h' (J 0) = simpleCoroot 0 from simple_coroot 0]
  simp only [simpleRoot_simpleCoroot]
  norm_num

theorem low_ne : low ≠ lam := by
  intro he
  have hh := low_left
  rw [he,lam_coordinates] at hh
  norm_num at hh

theorem primitive_outside : primitive ∉ embed.range := by
  rintro ⟨x,hx⟩
  have hh : ⁅(G).h (J 0),x⁆ = (-2 : ℂ) • x := by
    apply embed_injective
    change embed (ι ((G).h (J 0)) • x) = _
    rw [map_smul,embed.map_smul_of_tower,hx]
    have he := primitive_weight ((hₛ) 0)
    rw [low_left] at he
    exact he
  have h0 : midWeight ((hₛ) 0) = (0:ℕ) := by rw [midWeight_coordinates,Nat.cast_zero];rfl
  apply no_raise_to_other_lower cartan Δ midWeight (J 0) (J 2) h0
    (label_injective.ne (by decide)) (cartan_entry 2 0) x hh
  apply embed_injective
  rw [show (1:ℕ) = 0+1 from rfl,Center.lowerVector_succ,Center.lowerVector_zero]
  change embed (ι ((eₛ) 0) • x) = embed (ι ((fₛ) 2) • v midWeight)
  rw [map_smul,map_smul,hx,embed_generator]
  exact raise_left

theorem primitive_lift (P : Submodule U (M lam)) (hp : embed.range ≤ P) :
    HighestWeightQuotient.IsHighestWeight cartan (nPos cartan Δ) low (P.mkQ primitive) := by
  let := lieRingModuleOfEnveloping (k:=ℂ) (g:=Algebra) («M»:=M lam ⧸ P)
  let := lieModuleOfEnveloping (k:=ℂ) (g:=Algebra) («M»:=M lam ⧸ P)
  have hm : ⁅(fₛ) 1,v lam⁆ ∈ P := hp ⟨_,embed_generator⟩
  constructor
  · intro x
    refine lie_eq_zero_of_mem_lieSpan_generators («M»:=M lam ⧸ P) (G).e (P.mkQ primitive) ?_ x.property
    intro i
    obtain ⟨j,rfl⟩ := label_exhaustive i
    change P.mkQ ⁅(eₛ) j,primitive⁆ = 0
    apply (Submodule.Quotient.mk_eq_zero P).mpr
    fin_cases j
    · change ⁅(eₛ) 0,primitive⁆ ∈ P
      rw [raise_left]
      exact P.smul_mem (ι ((fₛ) 2)) hm
    · change ⁅(eₛ) 1,primitive⁆ ∈ P
      rw [raise_center]
      exact P.zero_mem
    · change ⁅(eₛ) 2,primitive⁆ ∈ P
      rw [raise_right]
      exact P.neg_mem (P.smul_mem (ι ((fₛ) 0)) hm)
  · intro t
    exact (congrArg P.mkQ (primitive_weight t)).trans (P.mkQ.map_smul_of_tower _ _)

theorem primitive_mem : primitive ∈ maximalSubmodule cartan Δ lam := by
  let P := maximalSubmodule cartan Δ lam
  have h := primitive_lift P embed_le
  let a : M low →ₗ[U] SimpleQuotient cartan Δ lam :=
    HighestWeightQuotient.lift cartan (nPos cartan Δ) low h
  have ha : a (v low) = P.mkQ primitive := HighestWeightQuotient.lift_generator _ _ _ _
  apply (Submodule.Quotient.mk_eq_zero P).mp
  change P.mkQ primitive = 0
  rw [← ha,hom_simple_eq_zero_of_ne cartan Δ low lam low_ne a]
  rfl

theorem primitive_genuine :
    ∃ z : M lam ⧸ embed.range, z ≠ 0 ∧
      HighestWeightQuotient.IsHighestWeight cartan (nPos cartan Δ) low z :=
  ⟨_,fun he => primitive_outside ((Submodule.Quotient.mk_eq_zero _).mp he),
    primitive_lift _ le_rfl⟩

end BGG.Examples.Sl4.Singular
