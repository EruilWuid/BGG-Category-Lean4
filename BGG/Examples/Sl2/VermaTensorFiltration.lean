import BGG.Examples.Sl2.InCategoryO
import BGG.Enveloping.TensorAction

/-! The increasing filtration of a tensor product of two rank-one Verma modules (§1.5). -/
noncomputable section
namespace BGG.Sl2.Verma.TensorFiltration
open Module
open scoped TensorProduct Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction

variable (μ ν : ℂ)
local notation "T" => Delta μ ⊗[ℂ] Delta ν
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance diagonalAction : Module U T :=
  tensorEnvelopingModule (K := ℂ) (L := Algebra)

local instance diagonalTower : IsScalarTower ℂ U T :=
  tensorEnvelopingModule_isScalarTower (K := ℂ) (L := Algebra) (M := Delta μ) (N := Delta ν)

local instance diagonalComm : SMulCommClass U ℂ T :=
  tensorEnvelopingModule_smulCommClass (K := ℂ) (L := Algebra) (M := Delta μ) (N := Delta ν)

/-- Tensor basis element in the two monomial bases. -/
def pair (i j : ℕ) : T := monomial μ i ⊗ₜ[ℂ] monomial ν j

theorem lower_pair (i j : ℕ) :
    ι f • pair μ ν i j = pair μ ν (i+1) j + pair μ ν i (j+1) := by
  rw [pair,tensorEnvelopingModule_iota_tmul,f_monomial,f_monomial]
  rfl

/-- Level n contains all diagonal lowering strings through the first n+1
vectors on the horizontal axis of the tensor basis. -/
def level (n : ℕ) : Submodule ℂ T :=
  Submodule.span ℂ {z | ∃ i ≤ n, ∃ r : ℕ, z = (ι f)^r • pair μ ν i 0}

theorem string_mem {n i : ℕ} (hi : i ≤ n) (r : ℕ) :
    (ι f)^r • pair μ ν i 0 ∈ level μ ν n :=
  Submodule.subset_span ⟨i,hi,r,rfl⟩

theorem axis_mem {n i : ℕ} (hi : i ≤ n) : pair μ ν i 0 ∈ level μ ν n := by
  simpa only [pow_zero,one_smul] using string_mem μ ν hi 0

theorem lower_mem (n : ℕ) {z : T} (hz : z ∈ level μ ν n) :
    ι f • z ∈ level μ ν n := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,hi,r,rfl⟩ := hz
    rw [← mul_smul,← pow_succ']
    exact string_mem μ ν hi _
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx

/-- The Cartan, raising and lowering actions preserve the level on the axis. -/
theorem axis_action_mem {n i : ℕ} (hi : i ≤ n) (x : Algebra) :
    ι x • pair μ ν i 0 ∈ level μ ν n := by
  let S := level μ ν n
  rw [BGG.Sl2.decompose x]
  simp only [map_add,map_smul,add_smul,smul_assoc]
  refine S.add_mem (S.add_mem (S.smul_mem _ ?_) (S.smul_mem _ ?_))
    (S.smul_mem _ (lower_mem μ ν n (axis_mem μ ν hi)))
  · rw [pair,tensorEnvelopingModule_iota_tmul,h_monomial,h_monomial,
      ← TensorProduct.smul_tmul',TensorProduct.tmul_smul]
    exact S.add_mem (S.smul_mem _ (axis_mem μ ν hi)) (S.smul_mem _ (axis_mem μ ν hi))
  · rw [pair,tensorEnvelopingModule_iota_tmul,monomial_zero ν,e_generator,TensorProduct.tmul_zero,add_zero]
    cases i with
    | zero => rw [monomial_zero,e_generator,TensorProduct.zero_tmul]; exact S.zero_mem
    | succ j =>
      rw [e_monomial_succ,← TensorProduct.smul_tmul',← monomial_zero ν]
      exact S.smul_mem _ (axis_mem μ ν (show j ≤ n by omega))

/-- Commuting one Lie generator past a diagonal lowering step reduces the
number of steps in both terms. -/
theorem string_action_mem {n i : ℕ} (hi : i ≤ n) (r : ℕ) (x : Algebra) :
    ι x • ((ι f)^r • pair μ ν i 0) ∈ level μ ν n := by
  induction r generalizing x with
  | zero => rw [pow_zero,one_smul]; exact axis_action_mem μ ν hi x
  | succ r ih =>
    let z := (ι f)^r • pair μ ν i 0
    have h : ι x • (ι f • z) - ι f • (ι x • z) = ι ⁅x,f⁆ • z := by
      rw [← mul_smul (ι x) (ι f) z,← mul_smul (ι f) (ι x) z,← sub_smul,LieHom.map_lie]
      rfl
    rw [pow_succ',mul_smul,sub_eq_iff_eq_add.mp h]
    exact Submodule.add_mem _ (ih ⁅x,f⁆) (lower_mem μ ν n (ih x))

theorem action_mem (n : ℕ) (x : Algebra) (z : T) (hz : z ∈ level μ ν n) :
    ι x • z ∈ level μ ν n := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,hi,r,rfl⟩ := hz
    exact string_action_mem μ ν hi r x
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx

/-- The actual submodule over the entire enveloping algebra. -/
def stage (n : ℕ) : Submodule U T where
  __ := (level μ ν n).toAddSubmonoid
  smul_mem' a z hz := enveloping_smul_mem (level μ ν n) (action_mem μ ν n) a z hz

theorem stage_monotone : Monotone (stage μ ν) := by
  intro m n h
  change level μ ν m ≤ level μ ν n
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,hi,r,rfl⟩
  exact string_mem μ ν (hi.trans h) r

end BGG.Sl2.Verma.TensorFiltration
