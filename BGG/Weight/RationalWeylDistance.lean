import BGG.Weight.RationalWeylInvariantForm
import BGG.Weight.RootPairingWords
import Mathlib.Analysis.Convex.Hull

/-! Orbit-distance rigidity on a rational closed Weyl chamber and its faces. -/
noncomputable section
namespace BGG.Weight.RationalWeylDistance
open Module BGG.RootWords BGG.Weight.RationalWeylInvariantForm
variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] (P : RootPairing ι ℚ M N)
  [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic] (B : P.Base)

/-- The closed ordinary dominant chamber, expressed by inequalities on simple coroots. -/
def Closed (x : M) : Prop := ∀ i : B.support, 0 ≤ P.coroot' i x

/-- A point in the closure of the face of x satisfies every wall equality of x. -/
def InFaceClosure (x y : M) : Prop :=
  Closed P B x ∧ Closed P B y ∧ ∀ i : B.support, P.coroot' i x = 0 → P.coroot' i y = 0

theorem nonneg_on_positive {x : M} (hx : Closed P B x) {j : ι} (hj : B.IsPos j) :
    0 ≤ P.coroot' j x := by
  have hpair : 0 ≤ form P B x (P.root j) := by
    apply hj.induction_on_add
    · intro k hk
      rw [form_root]
      exact mul_nonneg (mul_nonneg (by norm_num) (hx ⟨k,hk⟩)) (form_pos P B (P.ne_zero k)).le
    · intro a k c hroot ha hk
      rw [hroot,map_add,form_root P B k]
      exact add_nonneg ha (mul_nonneg (mul_nonneg (by norm_num) (hx ⟨k,hk⟩)) (form_pos P B (P.ne_zero k)).le)
  rw [form_root] at hpair
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hpair (form_pos P B (P.ne_zero j)))
    (by norm_num : (0:ℚ) < 1/2)

/-- A linear form nonnegative on simple roots is maximized at the chamber point. If the
point lies on every simple wall on which the form vanishes, the maximizing orbit point is unique. -/
theorem linearForm_max_rigid (y : M) (hy : Closed P B y) (f : M →ₗ[ℚ] ℚ)
    (hf : ∀ i : B.support, 0 ≤ f (P.root i))
    (hface : ∀ i : B.support, f (P.root i) = 0 → P.coroot' i y = 0)
    (g : P.weylGroup) : f (g • y) ≤ f y ∧ (f (g • y) = f y → g • y = y) := by
  obtain ⟨a,rfl,hmin⟩ := exists_minimal_word P B g
  induction a with
  | nil => simp
  | cons i a ih =>
    let v := word P B a
    let c := P.coroot' i (v • y)
    let p := f (P.root i)
    have hc : 0 ≤ c := by
      change 0 ≤ P.coroot' i (word P B a • y)
      rw [coroot_smul]
      exact nonneg_on_positive P B hy (minimal_head_positive P B i a hmin)
    have hp : 0 ≤ p := hf i
    obtain ⟨hle,hrig⟩ := ih (minimal_tail P B i a hmin)
    have hstep : word P B (i::a) • y = v • y - c • P.root i := by
      rw [word_cons,mul_smul]; exact P.reflection_apply i _
    have hpair : f (word P B (i::a) • y) = f (v • y) - c * p := by
      rw [hstep, map_sub, f.map_smul, smul_eq_mul]
    constructor
    · rw [hpair]; exact (sub_le_self _ (mul_nonneg hc hp)).trans hle
    · intro he
      rw [hpair] at he
      change f (v • y) ≤ f y at hle
      have h0 := mul_nonneg hc hp
      have hv := hrig (by linarith : f (v • y) = f y)
      have hz : c * p = 0 := by linarith
      have hc0 : c = 0 := by
        rcases mul_eq_zero.mp hz with h | h
        · exact h
        · change P.coroot' i (v • y) = 0
          rw [hv]
          exact hface i h
      rw [hstep,hc0,zero_smul,sub_zero,hv]

/-- Closed-chamber scalar product is maximized at the original orbit point; in the closure
of the source face every maximizer represents that same point. -/
theorem pairing_max_rigid (x y : M) (hF : InFaceClosure P B x y) (g : P.weylGroup) :
    form P B x (g • y) ≤ form P B x y ∧
      (form P B x (g • y) = form P B x y → g • y = y) := by
  apply linearForm_max_rigid P B y hF.2.1 (form P B x) _ _ g
  · intro i
    rw [form_root]
    exact mul_nonneg (mul_nonneg (by norm_num) (hF.1 i)) (form_pos P B (P.ne_zero i)).le
  · intro i h
    rw [form_root] at h
    have hn := (form_pos P B (P.ne_zero i)).ne'
    have hxi : P.coroot' i x = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hn)).resolve_left (by norm_num)
    exact hF.2.2 i hxi

/-- Squared distance for the rational Weyl-invariant form. -/
def distanceSq (x y : M) : ℚ := form P B (y-x) (y-x)

theorem distanceSq_expand (x y : M) :
    distanceSq P B x y = form P B x x + form P B y y - 2 * form P B x y := by
  simp only [distanceSq,LinearMap.map_sub₂,LinearMap.sub_apply,map_sub]
  rw [show form P B y x = form P B x y from (invariantForm P B).symm.eq y x]
  ring

/-- The closest point of the orbit of y to x is y, with equality allowed for its stabilizer. -/
theorem orbit_distance (x y : M) (h : InFaceClosure P B x y) (g : P.weylGroup) :
    distanceSq P B x y ≤ distanceSq P B x (g • y) ∧
      (distanceSq P B x (g • y) = distanceSq P B x y ↔ g • y = y) := by
  obtain ⟨hle,he⟩ := pairing_max_rigid P B x y h g
  constructor
  · rw [distanceSq_expand,distanceSq_expand,form_invariant]; linarith
  · constructor
    · intro hd
      rw [distanceSq_expand,distanceSq_expand,form_invariant] at hd
      exact he (by linarith)
    · rintro h'; rw [h']

theorem self_nonneg (x : M) : 0 ≤ form P B x x := by
  by_cases h : x = 0
  · simp [h]
  · exact (form_pos P B h).le

/-- The rational ball of squared radius c centered at zero is convex. -/
theorem ball_convex (c : ℚ) : Convex ℚ {v : M | form P B v v ≤ c} := by
  intro x hx y hy a b ha hb hab
  change form P B x x ≤ c at hx
  change form P B y y ≤ c at hy
  change form P B (a • x + b • y) (a • x + b • y) ≤ c
  have hs := (invariantForm P B).symm.eq y x
  change form P B y x = form P B x y at hs
  have hnon := self_nonneg P B (x-y)
  simp only [LinearMap.map_sub₂,LinearMap.sub_apply,map_sub,hs] at hnon
  have hv := mul_nonneg (mul_nonneg ha hb) hnon
  have hav := mul_nonneg ha (sub_nonneg.mpr hx)
  have hbv := mul_nonneg hb (sub_nonneg.mpr hy)
  simp only [LinearMap.map_add₂,LinearMap.map_smul₂,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,smul_eq_mul,hs]
  have hb' : b = 1-a := by linarith
  rw [hb'] at hv hbv ⊢
  nlinarith only [hv,hav,hbv]

/-- The convex hull of the ordinary Weyl orbit stays inside its squared-norm ball. -/
theorem orbit_hull_norm_le (δ z : M)
    (hz : z ∈ convexHull ℚ (Set.range (fun g : P.weylGroup => g • δ))) :
    form P B z z ≤ form P B δ δ := by
  apply convexHull_min (t := {v : M | form P B v v ≤ form P B δ δ}) _ (ball_convex P B _) hz
  rintro _ ⟨g,rfl⟩
  exact (form_invariant P B g δ δ).le

/-- Geometric form of the key exclusion: a competing displacement in the orbit polytope
cannot carry x to a different Weyl translate of the allowed target y. -/
theorem orbit_hull_exclusion (x y z : M) (hf : InFaceClosure P B x y)
    (hz : z ∈ convexHull ℚ (Set.range (fun g : P.weylGroup => g • (y-x))))
    (g : P.weylGroup) (he : x+z = g • y) : z = y-x := by
  have hn := orbit_hull_norm_le P B (y-x) z hz
  obtain ⟨hl,hr⟩ := orbit_distance P B x y hf g
  have hdiff : g • y - x = z := by rw [← he]; abel
  have hle : distanceSq P B x (g • y) ≤ distanceSq P B x y := by
    change form P B (g • y-x) (g • y-x) ≤ _
    rwa [hdiff]
  have he' := hr.mp (le_antisymm hle hl)
  rw [he'] at he
  rw [← he]; abel
end BGG.Weight.RationalWeylDistance
