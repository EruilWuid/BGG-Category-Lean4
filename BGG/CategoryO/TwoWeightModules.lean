import BGG.CategoryO.Idempotents
import Mathlib.LinearAlgebra.Isomorphisms

/-! Elementary module lemmas for the rank-one classification of §3.12. -/
noncomputable section
namespace BGG.TwoWeight
variable {R X A B D S T : Type*} [Ring R]
    [AddCommGroup X] [Module R X] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]
    [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]
set_option maxHeartbeats 1400000

/-- A split copy of a nonzero module exhausts an indecomposable target. -/
theorem equiv_of_retract [Nontrivial A] (hX : ModuleIndecomposable R X)
    (g : A →ₗ[R] X) (r : X →ₗ[R] A) (hr : ∀ a, r (g a) = a) :
    Nonempty (X ≃ₗ[R] A) := by
  have hi : Function.Injective g := Function.LeftInverse.injective hr
  let e := g.comp r
  have he : IsIdempotentElem e := by
    show e * e = e
    ext x
    change g (r (g (r x))) = g (r x)
    rw [hr]
  rcases hX.idempotent_eq_zero_or_one e he with hz|ho
  · obtain ⟨a,ha⟩ := exists_ne (0 : A)
    have hf : e (g a) = g a := congrArg g (hr a)
    rw [hz,LinearMap.zero_apply] at hf
    exact (ha (hi (hf.symm.trans (map_zero g).symm))).elim
  · exact ⟨(LinearEquiv.ofBijective g ⟨hi,fun x => ⟨r x,DFunLike.congr_fun ho x⟩⟩).symm⟩

/-- Quotient by the common kernel of a surjection and another map. -/
theorem descend_injective (q : A →ₗ[R] S) (g : A →ₗ[R] X)
    (hq : Function.Surjective q) (h : q.ker = g.ker) :
    ∃ l : S →ₗ[R] X, Function.Injective l ∧ ∀ a, l (q a) = g a := by
  let e := q.quotKerEquivOfSurjective hq
  let m := q.ker.liftQ g h.le
  have hm : Function.Injective m := LinearMap.ker_eq_bot.mp (q.ker.ker_liftQ_eq_bot' g h)
  refine ⟨m.comp e.symm.toLinearMap,hm.comp e.symm.injective,?_⟩
  intro a
  change m (e.symm (e (q.ker.mkQ a))) = g a
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- A lift that kills the entire radical of the covering object splits the quotient. -/
theorem equiv_of_lift_kernel [Nontrivial S] (hX : ModuleIndecomposable R X)
    (q : A →ₗ[R] S) (hq : Function.Surjective q)
    (f : X →ₗ[R] S) (g : A →ₗ[R] X) (hg : ∀ a, f (g a) = q a)
    (hk : q.ker = g.ker) : Nonempty (X ≃ₗ[R] S) := by
  obtain ⟨l,_,hl⟩ := descend_injective q g hq hk
  apply equiv_of_retract hX l f
  intro s
  obtain ⟨a,rfl⟩ := hq s
  rw [hl,hg]

/-- In the image of a length-two uniserial module, every nonzero proper
submodule is the image of its unique maximal submodule. -/
theorem unique_middle (i : A →ₗ[R] B)
    (N : Submodule R A) (ha : IsAtom N) (hm : ∀ Z : Submodule R A, Z ≠ ⊤ → Z ≤ N)
    (Y : Submodule R B) (hy : Y ≠ ⊥) (hyi : Y < i.range) : Y = N.map i := by
  have he : (Y.comap i).map i = Y := Submodule.map_comap_eq_of_le hyi.le
  have hn : Y.comap i ≠ ⊥ := fun hz => hy (he.symm.trans (by rw [hz,Submodule.map_bot]))
  have ht : Y.comap i ≠ ⊤ := by
    intro hz
    apply hyi.ne
    exact he.symm.trans (by rw [hz,Submodule.map_top])
  rw [(ha.le_iff_eq hn).mp (hm _ ht)] at he
  exact he.symm

/-- If the large cover is also injective, a copy of the smaller projective
in an indecomposable module either splits or forces the whole large cover. -/
theorem equiv_of_small_mono [Nontrivial A] [Nontrivial B] (hX : ModuleIndecomposable R X)
    (i : A →ₗ[R] B) (hi : Function.Injective i)
    (hmax : ∀ Z : Submodule R B, Z ≠ ⊤ → Z ≤ i.range)
    (g : A →ₗ[R] X) (j : X →ₗ[R] B) (hj : ∀ a, j (g a) = i a)
    (hsplit : ∀ t : X →ₗ[R] B, Function.Surjective t → ∃ l : B →ₗ[R] X, ∀ y, t (l y) = y) :
    Nonempty (X ≃ₗ[R] A) ∨ Nonempty (X ≃ₗ[R] B) := by
  by_cases hs : Function.Surjective j
  · obtain ⟨l,hl⟩ := hsplit j hs
    exact Or.inr (equiv_of_retract hX l j hl)
  · have hle := hmax j.range (mt LinearMap.range_eq_top.mp hs)
    let e := LinearEquiv.ofInjective i hi
    let r := e.symm.toLinearMap.comp (j.codRestrict i.range (fun x => hle ⟨x,rfl⟩))
    left
    apply equiv_of_retract hX g r
    intro a
    apply e.injective
    rw [show r (g a) = e.symm _ from rfl, LinearEquiv.apply_symm_apply]
    exact Subtype.ext (hj a)

/-- The two possible kernels of a lift from a length-two cover. -/
theorem small_lift [Nontrivial S] (hX : ModuleIndecomposable R X)
    (q : A →ₗ[R] S) (hq : Function.Surjective q) (ha : IsAtom q.ker)
    (f : X →ₗ[R] S) (g : A →ₗ[R] X) (hg : ∀ a, f (g a) = q a) :
    Nonempty (X ≃ₗ[R] S) ∨ Function.Injective g := by
  by_cases hi : g.ker = ⊥
  · exact Or.inr (LinearMap.ker_eq_bot.mp hi)
  have hle : g.ker ≤ q.ker := by
    intro x hx
    exact (hg x).symm.trans (by rw [show g x = 0 from hx,map_zero])
  exact Or.inl (equiv_of_lift_kernel hX q hq f g hg ((ha.le_iff_eq hi).mp hle).symm)

/-- The three possible kernels of a lift from the length-three cover.
The sole nonzero intermediate case gives an embedding of D. -/
theorem large_lift [Nontrivial T] (hX : ModuleIndecomposable R X)
    (q : B →ₗ[R] T) (hq : Function.Surjective q) (i : A →ₗ[R] B) (he : q.ker = i.range)
    (N : Submodule R A) (ha : IsAtom N) (hm : ∀ Z : Submodule R A, Z ≠ ⊤ → Z ≤ N)
    (r : B →ₗ[R] D) (hr : Function.Surjective r) (hr₀ : r.ker ≠ ⊥) (hr₁ : r.ker < i.range)
    (f : X →ₗ[R] T) (g : B →ₗ[R] X) (hg : ∀ a, f (g a) = q a) :
    Nonempty (X ≃ₗ[R] T) ∨ Function.Injective g ∨
      ∃ l : D →ₗ[R] X, Function.Injective l := by
  by_cases hi : g.ker = ⊥
  · exact Or.inr (Or.inl (LinearMap.ker_eq_bot.mp hi))
  have hle : g.ker ≤ q.ker := by
    intro x hx
    exact (hg x).symm.trans (by rw [show g x = 0 from hx,map_zero])
  rcases hle.eq_or_lt with hk|hk
  · exact Or.inl (equiv_of_lift_kernel hX q hq f g hg hk.symm)
  rw [he] at hk
  have heq := (unique_middle i N ha hm _ hr₀ hr₁).trans
    (unique_middle i N ha hm _ hi hk).symm
  obtain ⟨l,hl,_⟩ := descend_injective r g hr heq
  exact Or.inr (Or.inr ⟨l,hl⟩)

end BGG.TwoWeight
