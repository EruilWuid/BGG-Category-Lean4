import BGG.Lie.Sl2
import BGG.Examples.Sl2.Model
import BGG.Verma.Relations
import BGG.Enveloping.Action

noncomputable section
namespace BGG.Sl2.Verma
attribute [local instance 100] LieRing.ofAssociativeRing

def representation (μ : ℂ) : Algebra →ₗ⁅ℂ⁆ Module.End ℂ Space :=
  BGG.Sl2.representation (cartan μ) (raise μ) lower
    (cartan_raise μ) (cartan_lower μ) (raise_lower μ)

@[simp] theorem representation_e (μ : ℂ) : representation μ e = raise μ :=
  BGG.Sl2.representation_e _ _ _ _ _ _
@[simp] theorem representation_f (μ : ℂ) : representation μ f = lower :=
  BGG.Sl2.representation_f _ _ _ _ _ _
@[simp] theorem representation_h (μ : ℂ) : representation μ h = cartan μ :=
  BGG.Sl2.representation_h _ _ _ _ _ _

abbrev U := UniversalEnvelopingAlgebra ℂ Algebra
abbrev ι : Algebra →ₗ⁅ℂ⁆ U := UniversalEnvelopingAlgebra.ι ℂ

def relations (μ : ℂ) : Fin 2 → U × ℂ := ![(ι e, 0), (ι h, μ)]
abbrev Delta (μ : ℂ) := BGG.RelationQuotient (relations μ)
def generator (μ : ℂ) : Delta μ := BGG.RelationQuotient.generator (relations μ)

@[simp] theorem e_generator (μ : ℂ) : ι e • generator μ = 0 := by
  have hr := BGG.RelationQuotient.relation (relations μ) 0
  change ι e • generator μ = (0 : ℂ) • generator μ at hr
  simpa using hr
@[simp] theorem h_generator (μ : ℂ) : ι h • generator μ = μ • generator μ := by
  exact BGG.RelationQuotient.relation (relations μ) 1

theorem highest_relations (μ : ℂ) :
    letI := BGG.envelopingModule (representation μ)
    ∀ i, (relations μ i).1 • v 0 = (relations μ i).2 • v 0 := by
  letI := BGG.envelopingModule (representation μ)
  intro i
  fin_cases i
  · change UniversalEnvelopingAlgebra.lift ℂ (representation μ) (ι e) (v 0) = (0 : ℂ) • v 0
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    simp
  · change UniversalEnvelopingAlgebra.lift ℂ (representation μ) (ι h) (v 0) = μ • v 0
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    simp

def toModel (μ : ℂ) : Delta μ →ₗ[ℂ] Space := by
  letI := BGG.envelopingModule (representation μ)
  letI := BGG.envelopingModule_isScalarTower (representation μ)
  exact BGG.RelationQuotient.universalLinearMap (relations μ) (highest_relations μ)
@[simp] theorem toModel_generator (μ : ℂ) : toModel μ (generator μ) = v 0 := by
  simp [toModel, generator]

theorem generator_ne_zero (μ : ℂ) : generator μ ≠ 0 := by
  intro hz
  have hx := toModel_generator μ
  rw [hz, map_zero] at hx
  exact v_ne_zero 0 hx.symm

theorem toModel_ι_smul (μ : ℂ) (x : Algebra) (q : Delta μ) :
    toModel μ (ι x • q) = representation μ x (toModel μ q) := by
  letI := BGG.envelopingModule (representation μ)
  letI := BGG.envelopingModule_isScalarTower (representation μ)
  change (BGG.RelationQuotient.universalMapOfScalar (relations μ) (highest_relations μ)) (ι x • q) = _
  rw [map_smul]
  exact BGG.envelopingModule_ι_smul (representation μ) x _

def monomial (μ : ℂ) (n : ℕ) : Delta μ := (ι f)^n • generator μ
@[simp] theorem monomial_zero (μ : ℂ) : monomial μ 0 = generator μ := by simp [monomial]
@[simp] theorem f_monomial (μ : ℂ) (n : ℕ) : ι f • monomial μ n = monomial μ (n+1) := by
  simp [monomial, pow_succ', mul_smul]
@[simp] theorem toModel_monomial (μ : ℂ) (n : ℕ) : toModel μ (monomial μ n) = v n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← f_monomial, toModel_ι_smul, representation_f, ih, lower_v]

theorem action_commute (μ : ℂ) (x y : Algebra) (q : Delta μ) :
    ι x • (ι y • q) = ι y • (ι x • q) + ι ⁅x, y⁆ • q := by
  have hh : ι x • (ι y • q) - ι y • (ι x • q) = ι ⁅x,y⁆ • q := by
    rw [← mul_smul, ← mul_smul, ← sub_smul]
    congr 1
    exact (LieHom.map_lie ι x y).symm
  exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)

@[simp] theorem h_monomial (μ : ℂ) (n : ℕ) :
    ι h • monomial μ n = (μ - 2 * (n : ℂ)) • monomial μ n := by
  induction n with
  | zero => simpa only [monomial_zero, Nat.cast_zero, mul_zero, sub_zero] using h_generator μ
  | succ n ih =>
    rw [← f_monomial, action_commute, ih, lie_h_f, map_smul, smul_assoc,
      smul_comm (ι f) (μ - 2 * (n : ℂ)), f_monomial]
    simp only [Nat.cast_succ]
    module

@[simp] theorem e_monomial_succ (μ : ℂ) (n : ℕ) :
    ι e • monomial μ (n+1) = ((n + 1 : ℂ) * (μ - n)) • monomial μ n := by
  induction n with
  | zero =>
    rw [← f_monomial, action_commute, monomial_zero, e_generator, smul_zero,
      zero_add, lie_e_f, h_generator]
    simp
  | succ n ih =>
    rw [← f_monomial μ (n+1), action_commute, ih, lie_e_f, h_monomial,
      smul_comm (ι f) (((n : ℂ) + 1) * (μ - n)), f_monomial]
    simp only [Nat.cast_succ]
    module
def fromModel (μ : ℂ) : Space →ₗ[ℂ] Delta μ := Finsupp.linearCombination ℂ (monomial μ)
@[simp] theorem fromModel_v (μ : ℂ) (n : ℕ) : fromModel μ (v n) = monomial μ n := by
  simp [fromModel, v]

theorem toModel_fromModel (μ : ℂ) (w : Space) : toModel μ (fromModel μ w) = w := by
  have hh : (toModel μ).comp (fromModel μ) = LinearMap.id := by
    apply ext_basis
    intro n
    simp
  exact LinearMap.congr_fun hh w

theorem monomials_span (μ : ℂ) :
    Submodule.span ℂ (Set.range (monomial μ)) = ⊤ := by
  let N : Submodule ℂ (Delta μ) := Submodule.span ℂ (Set.range (monomial μ))
  have hn (n : ℕ) : monomial μ n ∈ N := Submodule.subset_span ⟨n, rfl⟩
  have hN : ∀ (x : Algebra) (w : Delta μ), w ∈ N → ι x • w ∈ N := by
    intro x w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨n, rfl⟩ := hw
      rw [BGG.Sl2.decompose x]
      simp only [map_add, map_smul, add_smul, smul_assoc]
      refine N.add_mem (N.add_mem (N.smul_mem _ ?_) (N.smul_mem _ ?_)) (N.smul_mem _ ?_)
      · rw [h_monomial]
        exact N.smul_mem _ (hn n)
      · cases n with
        | zero => simpa only [monomial_zero, e_generator] using N.zero_mem
        | succ n => rw [e_monomial_succ]; exact N.smul_mem _ (hn n)
      · rw [f_monomial]
        exact hn (n+1)
    | zero => simpa using N.zero_mem
    | add a b ha hb ia ib => simpa only [smul_add] using N.add_mem ia ib
    | smul c a ha ih =>
      rw [smul_comm]
      exact N.smul_mem c ih
  apply top_unique
  intro q hq
  obtain ⟨a, ha⟩ := BGG.RelationQuotient.exists_smul_generator (relations μ) q
  rw [← ha]
  exact BGG.enveloping_smul_mem N hN a (generator μ) (by simpa only [monomial_zero] using hn 0)

theorem fromModel_toModel (μ : ℂ) (q : Delta μ) : fromModel μ (toModel μ q) = q := by
  have hq : q ∈ Submodule.span ℂ (Set.range (monomial μ)) := by rw [monomials_span]; trivial
  induction hq using Submodule.span_induction with
  | mem w hw => obtain ⟨n, rfl⟩ := hw; simp
  | zero => simp
  | add a b ha hb ia ib => simp only [map_add, ia, ib]
  | smul c a ha ih => simp only [map_smul, ih]

def quotientEquiv (μ : ℂ) : Delta μ ≃ₗ[ℂ] Space :=
  { toModel μ with
    invFun := fromModel μ
    left_inv := fromModel_toModel μ
    right_inv := toModel_fromModel μ }

@[simp] theorem quotientEquiv_generator (μ : ℂ) : quotientEquiv μ (generator μ) = v 0 :=
  toModel_generator μ
@[simp] theorem quotientEquiv_monomial (μ : ℂ) (n : ℕ) : quotientEquiv μ (monomial μ n) = v n :=
  toModel_monomial μ n

theorem quotientEquiv_ι_smul (μ : ℂ) (x : Algebra) (q : Delta μ) :
    quotientEquiv μ (ι x • q) = representation μ x (quotientEquiv μ q) :=
  toModel_ι_smul μ x q
end BGG.Sl2.Verma
#print axioms BGG.Sl2.Verma.generator_ne_zero
#print axioms BGG.Sl2.Verma.quotientEquiv



