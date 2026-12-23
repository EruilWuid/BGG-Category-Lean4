import BGG.Weight.WeylFacetStabilizer

/-! Weyl chambers as translates of the open dominant chamber and the
positive roots on each side of a translated chamber. -/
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

local notation "A" => walls P B

def strictChamber : Set M := {x | ∀ i : B.support, 0 < P.coroot' i x}

theorem strict_iff_all_positive {x : M} : x ∈ strictChamber P B ↔ ∀ i, 0 < walls P B i x :=
  ⟨fun hx i => positive_coroot P B x hx i.property,
    fun h i => h ⟨i,B.isPos_of_mem_support i.property⟩⟩

theorem strict_is_facet {x : M} (hx : x ∈ strictChamber P B) :
    strictChamber P B = facet (A) x := by
  have hp := (strict_iff_all_positive P B).mp hx
  rw [← dominant_upper (A) hp]
  ext y
  rw [upper_regular_iff (A) (show regular (A) x from fun i => (hp i).ne'),strict_iff_all_positive]
  constructor
  · intro h
    exact Set.Subset.antisymm (fun i _ => hp i) (fun i _ => h i)
  · intro h i
    exact h.ge (show i ∈ positive (A) x from hp i)

theorem translated_sign {x : M} (hx : x ∈ strictChamber P B) (w : P.weylGroup) (a : ι) :
    0 < P.coroot' a (w • x) ↔ B.IsPos (P.weylGroupToPerm w⁻¹ a) := by
  rw [coroot_smul]
  let i := P.weylGroupToPerm w⁻¹ a
  constructor
  · intro h
    by_contra hn
    let := P.indexNeg
    have hop : B.IsPos (P.reflectionPerm i i) := (RootPairing.Base.IsPos.neg_iff_not B i).mpr hn
    have hh := positive_coroot P B x hx hop
    rw [opposite_evaluation] at hh
    exact h.not_ge (neg_pos.mp hh).le
  · exact positive_coroot P B x hx

omit [Fintype ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] in
theorem positive_on_facet {x y : M} (hy : y ∈ facet (A) x) (a : ι)
    (ha : 0 < P.coroot' a x) : 0 < P.coroot' a y := by
  by_cases h : B.IsPos a
  · exact hy.1.ge (show (⟨a,h⟩ : {i // B.IsPos i}) ∈ positive (A) x from ha)
  · let := P.indexNeg
    have hp : B.IsPos (P.reflectionPerm a a) := (RootPairing.Base.IsPos.neg_iff_not B a).mpr h
    have hx : P.coroot' (P.reflectionPerm a a) x < 0 := by rw [opposite_evaluation]; exact neg_lt_zero.mpr ha
    have ht : P.coroot' (P.reflectionPerm a a) y < 0 :=
      hy.2.ge (show (⟨_,hp⟩ : {i // B.IsPos i}) ∈ negative (A) x from hx)
    rw [opposite_evaluation] at ht
    exact neg_lt_zero.mp ht

def chamber (w : P.weylGroup) : Set M := (fun x => w • x) '' strictChamber P B

theorem chamber_facet (w : P.weylGroup) {x : M} (hx : x ∈ strictChamber P B) :
    chamber P B w = facet (A) (w • x) := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    constructor
    · ext a
      exact (translated_sign P B hz w a.val).trans (translated_sign P B hx w a.val).symm
    · ext a
      have he := (translated_sign P B hz w (P.reflectionPerm a.val a.val)).trans
        (translated_sign P B hx w (P.reflectionPerm a.val a.val)).symm
      rw [opposite_evaluation,opposite_evaluation,neg_pos,neg_pos] at he
      exact he
  · intro hy
    refine ⟨w⁻¹ • y,?_,smul_inv_smul w y⟩
    intro i
    have h : 0 < P.coroot' i (w⁻¹ • (w • x)) := by rw [inv_smul_smul]; exact hx i
    rw [coroot_smul] at h ⊢
    exact positive_on_facet P B hy _ h

theorem unique_chamber_translate (x : M) (hx : regular (A) x) :
    ∃! w : P.weylGroup, chamber P B w = facet (A) x := by
  obtain ⟨u,hu,huniq⟩ := unique_dominant_translate P B x hx
  refine ⟨u⁻¹,?_,?_⟩
  · dsimp only
    rw [chamber_facet P B u⁻¹ (show u • x ∈ strictChamber P B from hu),inv_smul_smul]
  · intro v hv
    obtain ⟨y,hy,he⟩ := (show x ∈ chamber P B v by rw [hv];exact mem_facet _ _)
    have hv' : v⁻¹ • x = y := by rw [← he,inv_smul_smul]
    have hl := huniq v⁻¹ (by dsimp only; rw [hv'];exact hy)
    rw [← hl,inv_inv]

end BGG.Weight.WeylFacet
