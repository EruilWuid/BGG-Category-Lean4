import BGG.CategoryO.StandardFiltrationExtensionSegments

/-! Actual kernel flags obtained by deleting a layer mapped isomorphically onto the target. -/
noncomputable section
namespace BGG.StandardFiltration
variable {A M N Λ : Type*} [Ring A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  {Δ : Λ → Type*} [∀ a, AddCommGroup (Δ a)] [∀ a, Module A (Δ a)]

/-- If one layer maps isomorphically onto the target, the actual kernel is an
extension of the preceding flag by the remaining quotient flag. The hypotheses
express respectively vanishing below that layer, surjectivity on it, and
injectivity of its induced quotient map. -/
def kernelOfLayer (F : StandardFiltration (A := A) Δ M)
    (f : M →ₗ[A] N) (i : Fin F.length)
    (hz : ∀ x ∈ F.step i.val, f x = 0)
    (hs : ∀ y : N, ∃ x ∈ F.step (i.val + 1), f x = y)
    (hk : ∀ x ∈ F.step (i.val + 1), f x = 0 → x ∈ F.step i.val) :
    StandardFiltration (A := A) Δ f.ker := by
  let a : F.step i.val →ₗ[A] f.ker := {
    toFun := fun x => ⟨x.val, hz x.val x.property⟩
    map_add' := fun _ _ => Subtype.ext rfl
    map_smul' := fun _ _ => Subtype.ext rfl }
  let b : f.ker →ₗ[A] M ⧸ F.step (i.val + 1) :=
    (F.step (i.val + 1)).mkQ.comp f.ker.subtype
  have ha : Function.Injective a := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : f.ker => (z : M)) he)
  have hb : Function.Surjective b := by
    intro z
    obtain ⟨x, rfl⟩ := (F.step (i.val + 1)).mkQ_surjective z
    obtain ⟨y, hy, hfy⟩ := hs (f x)
    have hm : x - y ∈ f.ker := by
      change f (x - y) = 0
      rw [map_sub, hfy, sub_self]
    refine ⟨⟨x - y, hm⟩, ?_⟩
    change (F.step (i.val + 1)).mkQ (x - y) = _
    have hy0 : (F.step (i.val + 1)).mkQ y = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hy
    rw [map_sub, hy0, sub_zero]
  have hex : Function.Exact a b := by
    intro x
    constructor
    · intro hx
      have hxQ : (x : M) ∈ F.step (i.val + 1) :=
        (Submodule.Quotient.mk_eq_zero _).mp hx
      exact ⟨⟨x.val, hk x.val hxQ x.property⟩, Subtype.ext rfl⟩
    · rintro ⟨y, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (F.step_le_successor i.val y.property)
  exact ofExact (F.initialSegment i.val (by omega))
    (F.suffix (i.val + 1) (by omega)) a b ha hb hex

@[simp] theorem kernelOfLayer_length (F : StandardFiltration (A := A) Δ M)
    (f : M →ₗ[A] N) (i : Fin F.length)
    (hz : ∀ x ∈ F.step i.val, f x = 0)
    (hs : ∀ y : N, ∃ x ∈ F.step (i.val + 1), f x = y)
    (hk : ∀ x ∈ F.step (i.val + 1), f x = 0 → x ∈ F.step i.val) :
    (F.kernelOfLayer f i hz hs hk).length = F.length - 1 := by
  change i.val + (F.length - (i.val + 1)) = F.length - 1
  omega

/-- Every surviving label comes from a layer other than the deleted one. -/
theorem kernelOfLayer_label (F : StandardFiltration (A := A) Δ M)
    (f : M →ₗ[A] N) (i : Fin F.length)
    (hz : ∀ x ∈ F.step i.val, f x = 0)
    (hs : ∀ y : N, ∃ x ∈ F.step (i.val + 1), f x = y)
    (hk : ∀ x ∈ F.step (i.val + 1), f x = 0 → x ∈ F.step i.val)
    (j : Fin (F.kernelOfLayer f i hz hs hk).length) :
    ∃ k : Fin F.length, k ≠ i ∧
      (F.kernelOfLayer f i hz hs hk).label j = F.label k := by
  change ∃ k : Fin F.length, k ≠ i ∧
    (if h : j.val < i.val then F.label ⟨j.val, by omega⟩
      else F.label ⟨j.val - i.val + (i.val + 1), by
        have hj := j.isLt
        change j.val < i.val + (F.length - (i.val + 1)) at hj
        omega⟩) = F.label k
  split_ifs with h
  · refine ⟨⟨j.val, by omega⟩, ?_, rfl⟩
    intro he
    have hv := congrArg Fin.val he
    dsimp only at hv
    omega
  · have hj := j.isLt
    change j.val < i.val + (F.length - (i.val + 1)) at hj
    refine ⟨⟨j.val - i.val + (i.val + 1), by omega⟩, ?_, rfl⟩
    intro he
    have hv := congrArg Fin.val he
    dsimp only at hv
    omega

/-- The first flag layer on which a nonzero linear map is nonzero. -/
theorem exists_first_nonzero_layer (F : StandardFiltration (A := A) Δ M)
    (f : M →ₗ[A] N) (hf : ∃ x, f x ≠ 0) :
    ∃ i : Fin F.length, (∀ x ∈ F.step i.val, f x = 0) ∧
      ∃ x ∈ F.step (i.val + 1), f x ≠ 0 := by
  classical
  have hn : ∃ n : ℕ, ∃ x ∈ F.step n, f x ≠ 0 := by
    obtain ⟨x, hx⟩ := hf
    exact ⟨F.length, x, F.mem_final x, hx⟩
  let n := Nat.find hn
  have hnle : n ≤ F.length := by
    apply Nat.find_min'
    obtain ⟨x, hx⟩ := hf
    exact ⟨x, F.mem_final x, hx⟩
  have hnpos : 0 < n := by
    obtain ⟨x, hx, hxq⟩ := Nat.find_spec hn
    by_contra h
    have he : n = 0 := by omega
    change x ∈ F.step n at hx
    rw [he, F.zero] at hx
    exact hxq (by rw [show x = 0 from hx, map_zero])
  let i : Fin F.length := ⟨n - 1, by omega⟩
  have hin : i.val + 1 = n := by dsimp [i]; omega
  refine ⟨i, ?_, ?_⟩
  · intro x hx
    by_contra hqx
    exact Nat.find_min hn (show i.val < Nat.find hn by dsimp [i, n] at *; omega)
      ⟨x, hx, hqx⟩
  · rw [hin]
    exact Nat.find_spec hn

/-- Descend a map vanishing on the lower stage to its identified standard factor. -/
def layerMap (F : StandardFiltration (A := A) Δ M) (f : M →ₗ[A] N)
    (i : Fin F.length) (hz : ∀ x ∈ F.step i.val, f x = 0) :
    Δ (F.label i) →ₗ[A] N :=
  (((F.step i.val).comap (F.step (i.val + 1)).subtype).liftQ
    (f.comp (F.step (i.val + 1)).subtype) (by intro x hx; exact hz x.val hx)).comp
      (F.factor i).symm.toLinearMap

/-- Evaluation of the descended map on an actual quotient representative. -/
theorem layerMap_apply (F : StandardFiltration (A := A) Δ M) (f : M →ₗ[A] N)
    (i : Fin F.length) (hz : ∀ x ∈ F.step i.val, f x = 0)
    (x : F.step (i.val + 1)) :
    F.layerMap f i hz (F.factor i
      (((F.step i.val).comap (F.step (i.val + 1)).subtype).mkQ x)) = f x := by
  dsimp only [layerMap, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- A genuine nonzero image on the upper stage makes the descended map nonzero. -/
theorem layerMap_ne_zero (F : StandardFiltration (A := A) Δ M) (f : M →ₗ[A] N)
    (i : Fin F.length) (hz : ∀ x ∈ F.step i.val, f x = 0)
    (hn : ∃ x ∈ F.step (i.val + 1), f x ≠ 0) : F.layerMap f i hz ≠ 0 := by
  intro he
  obtain ⟨x, hx, hnx⟩ := hn
  have h := F.layerMap_apply f i hz ⟨x, hx⟩
  rw [he, LinearMap.zero_apply] at h
  exact hnx h.symm

/-- Bijectivity of the descended map gives the precise stage conditions for a kernel flag. -/
theorem layerMap_bijective_conditions (F : StandardFiltration (A := A) Δ M)
    (f : M →ₗ[A] N) (i : Fin F.length)
    (hz : ∀ x ∈ F.step i.val, f x = 0)
    (hb : Function.Bijective (F.layerMap f i hz)) :
    (∀ y : N, ∃ x ∈ F.step (i.val + 1), f x = y) ∧
    (∀ x ∈ F.step (i.val + 1), f x = 0 → x ∈ F.step i.val) := by
  let S := (F.step i.val).comap (F.step (i.val + 1)).subtype
  constructor
  · intro y
    obtain ⟨z, hz'⟩ := hb.2 y
    obtain ⟨v, hv⟩ := S.mkQ_surjective ((F.factor i).symm z)
    refine ⟨v.val, v.property, ?_⟩
    have he : F.factor i (S.mkQ v) = z := by
      rw [hv]
      exact (F.factor i).apply_symm_apply z
    calc
      f v.val = F.layerMap f i hz (F.factor i (S.mkQ v)) :=
        (F.layerMap_apply f i hz v).symm
      _ = y := by rw [he, hz']
  · intro x hx hxq
    let v : F.step (i.val + 1) := ⟨x, hx⟩
    have he : F.factor i (S.mkQ v) = 0 := hb.1 (by
      rw [F.layerMap_apply f i hz v, hxq, map_zero])
    have he' : S.mkQ v = 0 :=
      (F.factor i).injective (he.trans (map_zero (F.factor i)).symm)
    exact (Submodule.Quotient.mk_eq_zero S).mp he'
end BGG.StandardFiltration


