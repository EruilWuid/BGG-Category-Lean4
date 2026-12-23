import BGG.Weight.WeylFacetSigns

/-! The closed dominant chamber is a fundamental domain. Equality in the
height inequality fixes every point on the same simple walls. -/
set_option Elab.async false
noncomputable section
namespace BGG.Weight.WeylFacet
open BGG.RootWords BGG.Weight.FacetSigns Module
open scoped Classical
variable {ι k M N : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  [Fintype ι] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  (P : RootPairing ι k M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (B : P.Base)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def dominant (x : M) := ∀ i : B.support, 0 ≤ P.coroot' i x

def height : M →ₗ[k] k := B.toWeightBasis.constr k (fun _ => (1:k))

omit [LinearOrder k] [IsStrictOrderedRing k] [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
theorem height_simple (i : B.support) : height P B (P.root i) = 1 := by
  rw [height,← B.toWeightBasis_apply,Basis.constr_basis]

omit [P.IsCrystallographic] [P.IsReduced] in
theorem exists_dominant (x : M) : ∃ w : P.weylGroup, dominant P B (w • x) := by
  let := Center.rootAutomorphism_finite P
  let := Fintype.ofFinite P.weylGroup
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image (Finset.univ : Finset P.weylGroup)
    (fun w => height P B (w • x)) Finset.univ_nonempty
  refine ⟨w,?_⟩
  intro i
  have h := hw (simple P B i*w) (Finset.mem_univ _)
  change height P B ((simple P B i*w) • x) ≤ height P B (w • x) at h
  rw [mul_smul] at h
  change height P B (P.reflection i (w • x)) ≤ _ at h
  rw [P.reflection_apply,map_sub,(height P B).map_smul _ (P.root i),smul_eq_mul,height_simple,mul_one] at h
  linarith only [h]

theorem height_rigid (x : M) (hx : dominant P B x) (g : P.weylGroup) :
    height P B (g • x) ≤ height P B x ∧
    (height P B (g • x) = height P B x →
      ∀ y, (∀ i : B.support, P.coroot' i x = 0 → P.coroot' i y = 0) → g • y = y) := by
  obtain ⟨a,rfl,hmin⟩ := exists_minimal_word P B g
  induction a with
  | nil => simp
  | cons i a ih =>
    let v := word P B a
    let c := P.coroot' i (v • x)
    have hc : 0 ≤ c := by
      unfold c v
      rw [coroot_smul]
      exact nonnegative_coroot P B x hx (minimal_head_positive P B i a hmin)
    have ht : height P B (word P B (i::a) • x) = height P B (v • x)-c := by
      rw [word_cons,mul_smul]
      change height P B (P.reflection i (v • x)) = _
      rw [P.reflection_apply,map_sub,(height P B).map_smul _ (P.root i),smul_eq_mul,height_simple,mul_one]
    obtain ⟨hle,hfix⟩ := ih (minimal_tail P B i a hmin)
    change height P B (v • x) ≤ height P B x at hle
    refine ⟨ht.le.trans ((sub_le_self _ hc).trans hle),?_⟩
    intro he y hy
    rw [ht] at he
    have heq : height P B (v • x) = height P B x := le_antisymm hle
      (he.ge.trans (sub_le_self _ hc))
    have hzero : c = 0 := sub_eq_self.mp (he.trans heq.symm)
    have hfx : v • x = x := hfix heq x (fun _ h => h)
    have hfy : v • y = y := hfix heq y hy
    have hiy : P.coroot' i y = 0 := hy i (by rw [← hfx]; exact hzero)
    rw [word_cons,mul_smul,hfy]
    change P.reflection i y = y
    rw [P.reflection_apply,hiy,zero_smul,sub_zero]

theorem dominant_unique {x y : M} (hx : dominant P B x) (hy : dominant P B y)
    (g : P.weylGroup) (he : g • x = y) : x = y := by
  have h₁ := height_rigid P B x hx g
  have h₂ := (height_rigid P B y hy g⁻¹).1
  rw [← he,inv_smul_smul] at h₂
  exact (h₁.2 (le_antisymm h₁.1 h₂) x (fun _ h => h)).symm.trans he

include B in
theorem fixes_of_zero_walls (x y : M) (g : P.weylGroup) (hg : g • x = x)
    (hy : ∀ i, P.coroot' i x = 0 → P.coroot' i y = 0) : g • y = y := by
  obtain ⟨w,hw⟩ := exists_dominant P B x
  have hx : (w*g*w⁻¹) • (w • x) = w • x := by rw [mul_smul,inv_smul_smul,mul_smul,hg]
  have h := (height_rigid P B _ hw (w*g*w⁻¹)).2 (congrArg (height P B) hx) (w • y)
    (fun i => by rw [coroot_smul,coroot_smul];exact hy _)
  rw [mul_smul,inv_smul_smul,mul_smul] at h
  simpa only [inv_smul_smul] using congrArg (fun z : M => w⁻¹ • z) h

end BGG.Weight.WeylFacet
