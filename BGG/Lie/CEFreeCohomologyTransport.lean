import BGG.Lie.CEFreeCohomology
import BGG.Lie.CEFreeNaturality

/-! Transport ordinary Chevalley–Eilenberg cohomology along Lie and coefficient maps. -/

noncomputable section

namespace BGG.CEFreeCohomologyTransport

open CEAugmentation CEFreeCochains CEFreeCohomology
open scoped TensorProduct

universe u

variable {K L J M P : Type u} [Field K] [NeZero (2 : K)]
  [LieRing L] [LieAlgebra K L] [LieRing J] [LieAlgebra K J]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup P] [Module K P] [Module (UniversalEnvelopingAlgebra K J) P]
  [IsScalarTower K (UniversalEnvelopingAlgebra K J) P]
  [SMulCommClass (UniversalEnvelopingAlgebra K J) K P]

local notation "UL" => UniversalEnvelopingAlgebra K L

/-- Pull back the exterior argument and apply the coefficient map to the value. -/
def cochainMap (j : L →ₗ⁅K⁆ J) (q : P →ₗ[K] M) (n : ℕ) :
    ((⋀[K]^n J) →ₗ[K] P) →ₗ[K] ((⋀[K]^n L) →ₗ[K] M) where
  toFun f := q.comp (f.comp (exteriorPower.map n j.toLinearMap))
  map_add' f g := by
    apply LinearMap.ext
    intro z
    simp [LinearMap.comp_apply]
  map_smul' r f := by
    apply LinearMap.ext
    intro z
    simp [LinearMap.comp_apply]

private theorem extend_cochainMap (j : L →ₗ⁅K⁆ J) (q : P →ₗ[K] M)
    (hq : ∀ (a : UL) (p : P), q ((BGG.PBW.envelopingMap j) a • p) = a • q p)
    (n : ℕ) (f : (⋀[K]^n J) →ₗ[K] P)
    (z : UL ⊗[K] (⋀[K]^n L)) :
    extend (cochainMap j q n f) z = q (extend f (freeChainMap j n z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a x =>
    rw [extend_tmul, freeChainMap_tmul, extend_tmul, hq]
    rfl

private theorem boundary_natural (j : L →ₗ⁅K⁆ J) (n : ℕ) (z : UL ⊗[K] (⋀[K]^(n+1) L)) :
    freeChainMap j n (freeBoundaryU n z) = freeBoundaryU n (freeChainMap j (n+1) z) := by
  simpa only [LinearMap.comp_apply, ← freeBoundaryU_restrictScalars,
    LinearMap.restrictScalars_apply] using LinearMap.congr_fun (freeChainMap_boundary j n) z

/-- The pullback commutes with the ordinary differential. -/
theorem differential_cochainMap (j : L →ₗ⁅K⁆ J) (q : P →ₗ[K] M)
    (hq : ∀ (a : UL) (p : P), q ((BGG.PBW.envelopingMap j) a • p) = a • q p)
    (n : ℕ) (f : (⋀[K]^n J) →ₗ[K] P) :
    differential n (cochainMap j q n f) = cochainMap j q (n+1) (differential n f) := by
  apply (cochainEquiv (n+1)).symm.injective
  change extend (differential n (cochainMap j q n f)) =
    extend (cochainMap j q (n+1) (differential n f))
  apply LinearMap.ext
  intro z
  rw [extend_differential, LinearMap.comp_apply, extend_cochainMap j q hq,
    boundary_natural, extend_cochainMap j q hq, extend_differential, LinearMap.comp_apply]

/-- Pull back a closed cochain. -/
def cocycleMap (j : L →ₗ⁅K⁆ J) (q : P →ₗ[K] M)
    (hq : ∀ (a : UL) (p : P), q ((BGG.PBW.envelopingMap j) a • p) = a • q p)
    (n : ℕ) : cocycles (K := K) (L := J) (M := P) n →ₗ[K]
    cocycles (K := K) (L := L) (M := M) n :=
  ((cochainMap j q n).comp (cocycles (K := K) (L := J) (M := P) n).subtype).codRestrict _
    (fun f => by
      change differential n (cochainMap j q n f.val) = 0
      rw [differential_cochainMap j q hq, show differential n f.val = 0 from f.property, map_zero])

/-- Pullback also respects boundaries, so it acts on the ordinary cohomology quotient. -/
def cohomologyMap (j : L →ₗ⁅K⁆ J) (q : P →ₗ[K] M)
    (hq : ∀ (a : UL) (p : P), q ((BGG.PBW.envelopingMap j) a • p) = a • q p)
    (n : ℕ) : Cohomology (K := K) (L := J) (M := P) n →ₗ[K]
    Cohomology (K := K) (L := L) (M := M) n :=
  (boundaries n).mapQ (boundaries n) (cocycleMap j q hq n) (by
    intro f hf
    cases n with
    | zero =>
      have hf' : f = 0 := by simpa only [boundaries, Submodule.mem_bot] using hf
      change cocycleMap j q hq 0 f ∈ (⊥ : Submodule K (cocycles (K := K) (L := L) (M := M) 0))
      simpa only [hf', map_zero, Submodule.mem_bot]
    | succ n =>
      obtain ⟨g, hg⟩ := hf
      change cocycleMap j q hq (n+1) f ∈ LinearMap.range (intoCocycles n)
      refine ⟨cochainMap j q n g, Subtype.ext ?_⟩
      change differential n (cochainMap j q n g) = cochainMap j q (n+1) f.val
      rw [differential_cochainMap j q hq]
      exact congrArg (cochainMap j q (n+1))
        (congrArg (fun (z : cocycles (K := K) (L := J) (M := P) (n+1)) => z.val) hg))

private theorem cochainMap_inverse (e : L ≃ₗ⁅K⁆ J) (s : P ≃ₗ[K] M)
    (n : ℕ) (f : (⋀[K]^n J) →ₗ[K] P) :
    cochainMap e.symm.toLieHom s.symm.toLinearMap n (cochainMap e.toLieHom s.toLinearMap n f) = f := by
  have h : e.toLieHom.toLinearMap.comp e.symm.toLieHom.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    exact e.apply_symm_apply
  have h' := congrArg (exteriorPower.map n) h
  rw [exteriorPower.map_comp, exteriorPower.map_id] at h'
  apply LinearMap.ext
  intro z
  change s.symm (s (f ((exteriorPower.map n e.toLieHom.toLinearMap).comp
    (exteriorPower.map n e.symm.toLieHom.toLinearMap) z))) = f z
  rw [h', LinearMap.id_apply, LinearEquiv.symm_apply_apply]

/-- A Lie equivalence and a coefficient linear equivalence give inverse maps of cochain spaces. -/
def cochainLinearEquiv (e : L ≃ₗ⁅K⁆ J) (s : P ≃ₗ[K] M) (n : ℕ) :
    ((⋀[K]^n J) →ₗ[K] P) ≃ₗ[K] ((⋀[K]^n L) →ₗ[K] M) where
  toLinearMap := cochainMap e.toLieHom s.toLinearMap n
  invFun := cochainMap e.symm.toLieHom s.symm.toLinearMap n
  left_inv := cochainMap_inverse e s n
  right_inv := cochainMap_inverse e.symm s.symm n

/-- Compatible inverse Lie and coefficient equivalences give an equivalence of cohomology. -/
def cohomologyEquiv (e : L ≃ₗ⁅K⁆ J) (s : P ≃ₗ[K] M)
    (hs : ∀ (a : UL) (p : P), s (BGG.PBW.envelopingMap e.toLieHom a • p) = a • s p)
    (hi : ∀ (a : UniversalEnvelopingAlgebra K J) (m : M),
      s.symm (BGG.PBW.envelopingMap e.symm.toLieHom a • m) = a • s.symm m)
    (n : ℕ) : Cohomology (K := K) (L := J) (M := P) n ≃ₗ[K]
      Cohomology (K := K) (L := L) (M := M) n where
  toLinearMap := cohomologyMap e.toLieHom s.toLinearMap hs n
  invFun := cohomologyMap e.symm.toLieHom s.symm.toLinearMap hi n
  left_inv c := by
    obtain ⟨f, rfl⟩ := (boundaries n).mkQ_surjective c
    change (boundaries n).mkQ (cocycleMap e.symm.toLieHom s.symm.toLinearMap hi n
      (cocycleMap e.toLieHom s.toLinearMap hs n f)) = (boundaries n).mkQ f
    exact congrArg (boundaries n).mkQ (Subtype.ext (cochainMap_inverse e s n f.val))
  right_inv c := by
    obtain ⟨f, rfl⟩ := (boundaries n).mkQ_surjective c
    change (boundaries n).mkQ (cocycleMap e.toLieHom s.toLinearMap hs n
      (cocycleMap e.symm.toLieHom s.symm.toLinearMap hi n f)) = (boundaries n).mkQ f
    exact congrArg (boundaries n).mkQ (Subtype.ext (cochainMap_inverse e.symm s.symm n f.val))

end BGG.CEFreeCohomologyTransport
