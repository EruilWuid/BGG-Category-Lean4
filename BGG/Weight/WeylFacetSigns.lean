import BGG.Weight.FacetChambers
import BGG.Weight.RootPairingWords
import BGG.Weight.RationalWeylChambers

/-! Real and rational Weyl facets as sign cells of the positive coroots. -/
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


omit [P.IsRootSystem] in
theorem coroot_positive_iff (a : ι) : B.IsPos a ↔ B.flip.IsPos a := by
  let := P.indexNeg
  have hflip (i : ι) : B.flip.IsPos (-i) ↔ ¬ B.flip.IsPos i := by
    have hf := RootPairing.Base.IsPos.neg_iff_not B.flip i
    change B.flip.IsPos (P.reflectionPerm i i) ↔ ¬ B.flip.IsPos i at hf
    exact hf
  apply B.induction_reflect a
  · intro i hi
    change B.IsPos (-i) ↔ B.flip.IsPos (-i)
    rw [RootPairing.Base.IsPos.neg_iff_not B i, hflip i]
    exact not_congr hi
  · intro i hi
    exact iff_of_true (B.isPos_of_mem_support hi) (B.flip.isPos_of_mem_support hi)
  · intro i j hi hj
    by_cases hij : i = j
    · subst i
      change B.IsPos (-j) ↔ B.flip.IsPos (-j)
      rw [RootPairing.Base.IsPos.neg_iff_not B j, hflip j]
      exact not_congr hi
    by_cases hp : B.IsPos i
    · exact iff_of_true (hp.reflectionPerm hj hij) ((hi.mp hp).reflectionPerm hj hij)
    by_cases he : P.reflectionPerm j i = j
    · rw [he]
      exact iff_of_true (B.isPos_of_mem_support hj) (B.flip.isPos_of_mem_support hj)
    have hn : ¬ B.IsPos (P.reflectionPerm j i) := by
      intro ht
      exact hp (by simpa using ht.reflectionPerm hj he)
    have hn' : ¬ B.flip.IsPos (P.reflectionPerm j i) := by
      intro ht
      apply hp
      apply hi.mpr
      simpa using ht.reflectionPerm hj he
    exact iff_of_false hn hn'


def walls : {a : ι // B.IsPos a} → M →ₗ[k] k := fun i => P.coroot' i.val

theorem positive_coroot (x : M) (hx : ∀ i : B.support, 0 < P.coroot' i x)
    {a : ι} (ha : B.IsPos a) : 0 < P.coroot' a x := by
  have hb := (coroot_positive_iff P B a).mp ha
  change 0 < P.toLinearMap x (P.flip.root a)
  apply hb.induction_on_add
  · intro i hi
    exact hx ⟨i,hi⟩
  · intro i j a he hi hj
    rw [he,map_add]
    exact add_pos hi (hx ⟨j,hj⟩)

theorem nonnegative_coroot (x : M) (hx : ∀ i : B.support, 0 ≤ P.coroot' i x)
    {a : ι} (ha : B.IsPos a) : 0 ≤ P.coroot' a x := by
  have hb := (coroot_positive_iff P B a).mp ha
  change 0 ≤ P.toLinearMap x (P.flip.root a)
  apply hb.induction_on_add
  · intro i hi
    exact hx ⟨i,hi⟩
  · intro i j a he hi hj
    rw [he,map_add]
    exact add_nonneg hi (hx ⟨j,hj⟩)

theorem positive_direction : ∃ x : M, ∀ i, 0 < walls P B i x := by
  let f := B.toCoweightBasis.constr k (fun _ => (1:k))
  let x := P.toLinearMap.toPerfPair.symm f
  have hx (i : B.support) : P.coroot' i x = 1 := by
    change P.toLinearMap (P.toLinearMap.toPerfPair.symm f) (P.coroot i) = _
    have he := congrArg (fun e : N →ₗ[k] k => e (P.coroot i))
      (P.toLinearMap.toPerfPair.apply_symm_apply f)
    change P.toLinearMap (P.toLinearMap.toPerfPair.symm f) (P.coroot i) = f (P.coroot i) at he
    rw [he,← B.toCoweightBasis_apply]
    change B.toCoweightBasis.constr k (fun _ => (1:k)) (B.toCoweightBasis i) = 1
    rw [Basis.constr_basis]
  exact ⟨x,fun i => positive_coroot P B x (fun j => by rw [hx]; exact one_pos) i.property⟩

theorem unique_chamber (x : M) :
    ∃! C : Set M, ∃ c, regular (walls P B) c ∧ C = facet (walls P B) c ∧
      facet (walls P B) x ⊆ upper (walls P B) c := by
  obtain ⟨z,hz⟩ := positive_direction P B
  exact unique_upper_chamber (walls P B) x z hz

theorem dominant_chamber_upper (x : M) (hx : ∀ i : B.support, 0 < P.coroot' i x) :
    upper (walls P B) x = facet (walls P B) x :=
  dominant_upper (walls P B) (fun i => positive_coroot P B x hx i.property)

end BGG.Weight.WeylFacet
