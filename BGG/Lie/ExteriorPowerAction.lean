import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Algebra.Lie.OfAssociative

/-! The infinitesimal action of an endomorphism on the actual exterior power. -/
noncomputable section
namespace BGG.ExteriorPowerAction
open scoped BigOperators
open Function
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Apply an endomorphism in one input slot of the universal wedge. -/
def slot (n : ℕ) (f : M →ₗ[R] M) (i : Fin n) :
    MultilinearMap R (fun _ : Fin n => M) (⋀[R]^n M) :=
  (exteriorPower.ιMulti R n).toMultilinearMap.compLinearMap
    (Function.update (fun _ => LinearMap.id) i f)

@[simp] theorem slot_apply (n : ℕ) (f : M →ₗ[R] M) (i : Fin n) (v : Fin n → M) :
    slot n f i v = exteriorPower.ιMulti R n (Function.update v i (f (v i))) := by
  classical
  unfold slot
  rw [MultilinearMap.compLinearMap_apply]
  apply congrArg (fun w : Fin n → M => exteriorPower.ιMulti R n w)
  funext j
  by_cases h : j = i <;> simp [h]

/-- The sum of slotwise endomorphisms is alternating. -/
def infinitesimalAlternating (n : ℕ) (f : M →ₗ[R] M) :
    M [⋀^Fin n]→ₗ[R] (⋀[R]^n M) where
  toMultilinearMap := ∑ i : Fin n, slot n f i
  map_eq_zero_of_eq' := by
    classical
    intro v i j hv hij
    change (∑ k : Fin n, slot n f k) v = 0
    simp only [sum_apply, slot_apply]
    let A := exteriorPower.ιMulti R n (M := M)
    have hout (k : Fin n) (hk : k ∉ ({i, j} : Finset (Fin n))) :
        A (Function.update v k (f (v k))) = 0 := by
      have hki : i ≠ k := by intro h; apply hk; simp [← h]
      have hkj : j ≠ k := by intro h; apply hk; simp [← h]
      apply A.map_eq_zero_of_eq _ _ hij
      simpa only [Function.update_of_ne hki, Function.update_of_ne hkj] using hv
    have hsum : (∑ k : Fin n, A (Function.update v k (f (v k)))) =
        A (Function.update v i (f (v i))) + A (Function.update v j (f (v j))) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset (Fin n)))
        (fun k _ hk => hout k hk)]
      simp [hij]
    have hswap : (Function.update v i (f (v i))) ∘ Equiv.swap i j =
        Function.update v j (f (v j)) := by
      funext k
      by_cases hki : k = i
      · subst k
        simp [hij, hij.symm, hv]
      by_cases hkj : k = j
      · subst k
        simp [hij, hv]
      simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
    change (∑ k : Fin n, A (Function.update v k (f (v k)))) = 0
    rw [hsum, ← hswap]
    exact A.map_add_swap _ hij

@[simp] theorem infinitesimalAlternating_apply (n : ℕ) (f : M →ₗ[R] M)
    (v : Fin n → M) :
    infinitesimalAlternating n f v =
      ∑ i, exteriorPower.ιMulti R n (Function.update v i (f (v i))) := by
  classical
  change (∑ i : Fin n, slot n f i) v = _
  simp only [sum_apply, slot_apply]

/-- The natural induced endomorphism; it acts on one wedge factor at a time. -/
def induced (n : ℕ) (f : M →ₗ[R] M) : (⋀[R]^n M) →ₗ[R] (⋀[R]^n M) :=
  exteriorPower.alternatingMapLinearEquiv (infinitesimalAlternating n f)

/-- The wedge Leibniz formula, with exactly one transformed factor in each summand. -/
@[simp] theorem induced_wedge (n : ℕ) (f : M →ₗ[R] M) (v : Fin n → M) :
    induced n f (exteriorPower.ιMulti R n v) =
      ∑ i, exteriorPower.ιMulti R n (Function.update v i (f (v i))) := by
  rw [induced, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    infinitesimalAlternating_apply]

/-- Endomorphism addition induces addition of the natural exterior operators. -/
theorem induced_add (n : ℕ) (f g : M →ₗ[R] M) :
    induced n (f + g) = induced n f + induced n g := by
  apply exteriorPower.linearMap_ext
  ext v
  simp only [LinearMap.compAlternatingMap_apply, induced_wedge, LinearMap.add_apply,
    AlternatingMap.map_update_add, Finset.sum_add_distrib]

/-- Endomorphism scaling induces scaling of the natural exterior operator. -/
theorem induced_smul (n : ℕ) (r : R) (f : M →ₗ[R] M) :
    induced n (r • f) = r • induced n f := by
  apply exteriorPower.linearMap_ext
  ext v
  simp only [LinearMap.compAlternatingMap_apply, induced_wedge, LinearMap.smul_apply,
    AlternatingMap.map_update_smul, Finset.smul_sum]

/-- A linear map from endomorphisms to the actual exterior-power endomorphisms. -/
def inducedLinear (n : ℕ) : (M →ₗ[R] M) →ₗ[R] ((⋀[R]^n M) →ₗ[R] (⋀[R]^n M)) where
  toFun := induced n
  map_add' := induced_add n
  map_smul' := induced_smul n

/-- Slotwise exterior operators preserve commutators. -/
theorem induced_commutator (n : ℕ) (f g : M →ₗ[R] M) :
    induced n f * induced n g - induced n g * induced n f =
      induced n (f * g - g * f) := by
  classical
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  let A := exteriorPower.ιMulti R n (M := M)
  let T (i j : Fin n) := A (Function.update (Function.update v i (g (v i))) j
    (f ((Function.update v i (g (v i))) j)))
  let U (i j : Fin n) := A (Function.update (Function.update v j (f (v j))) i
    (g ((Function.update v j (f (v j))) i)))
  have hterm (i j : Fin n) : T i j - U i j =
      if j = i then A (Function.update v i ((f * g - g * f) (v i))) else 0 := by
    by_cases hij : j = i
    · subst j
      simp only [T, U, Function.update_self, Function.update_idem,
        if_true, LinearMap.sub_apply, Module.End.mul_apply, AlternatingMap.map_update_sub]
    · have hji := Ne.symm hij
      simp only [T, U, Function.update_of_ne hij, Function.update_of_ne hji,
        if_neg hij]
      rw [Function.update_comm hji]
      exact sub_self _
  have hleft : induced n f (induced n g (A v)) = ∑ i, ∑ j, T i j := by
    simp only [A, induced_wedge, map_sum, T]
  have hright : induced n g (induced n f (A v)) = ∑ i, ∑ j, U i j := by
    simp only [A, induced_wedge, map_sum, U]
    exact Finset.sum_comm
  change induced n f (induced n g (A v)) - induced n g (induced n f (A v)) =
    induced n (f * g - g * f) (A v)
  rw [hleft, hright, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact (induced_wedge n (f * g - g * f) v).symm

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The natural exterior operator is a homomorphism of endomorphism Lie algebras. -/
def inducedLieHom (n : ℕ) : Module.End R M →ₗ⁅R⁆ Module.End R (⋀[R]^n M) where
  __ := inducedLinear n
  map_lie' {f g} := (induced_commutator n f g).symm

variable {L : Type*} [LieRing L] [LieAlgebra R L]
  [LieRingModule L M] [LieModule R L M]

/-- Pull the endomorphism action back along the induced natural Lie representation. -/
instance exteriorLieRingModule (n : ℕ) : LieRingModule L (⋀[R]^n M) :=
  LieRingModule.compLieHom (⋀[R]^n M)
    ((inducedLieHom n).comp (LieModule.toEnd R L M))

/-- The natural exterior action is linear in the Lie algebra and module arguments. -/
instance exteriorLieModule (n : ℕ) : LieModule R L (⋀[R]^n M) :=
  LieModule.compLieHom (⋀[R]^n M)
    ((inducedLieHom n).comp (LieModule.toEnd R L M))

/-- The constructed Lie action is the usual sum over the wedge factors. -/
theorem lie_wedge (n : ℕ) (x : L) (v : Fin n → M) :
    ⁅x, exteriorPower.ιMulti R n v⁆ =
      ∑ i, exteriorPower.ιMulti R n (Function.update v i ⁅x, v i⁆) := by
  change induced n (LieModule.toEnd R L M x) (exteriorPower.ιMulti R n v) = _
  exact induced_wedge n (LieModule.toEnd R L M x) v


/-- In degree zero the natural infinitesimal operator is zero. -/
theorem induced_degree_zero (f : M →ₗ[R] M) : induced 0 f = 0 := by
  apply exteriorPower.linearMap_ext
  ext v
  simp only [LinearMap.compAlternatingMap_apply, induced_wedge, LinearMap.zero_apply,
    Finset.univ_eq_empty, Finset.sum_empty]

/-- The constructed degree-zero Lie action is trivial. -/
theorem lie_degree_zero (x : L) (u : ⋀[R]^0 M) : ⁅x, u⁆ = 0 := by
  change induced 0 (LieModule.toEnd R L M x) u = 0
  rw [induced_degree_zero]
  rfl

end BGG.ExteriorPowerAction

