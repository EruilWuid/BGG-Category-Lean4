import BGG.Weight.AffineChamberCrossing

/-! Finite ordered crossing galleries assembled as actual chamber orbits. -/
noncomputable section
namespace BGG.RootAffine
open Set BGG.Weight.AffineHyperplane

/-- A finite chain of actual set-image steps composes to an element of the same subgroup. -/
theorem image_orbit_of_finite_chain {M : Type*} (J : Subgroup (Equiv.Perm M))
    (C : ℕ → Set M) (n : ℕ)
    (hstep : ∀ i < n, ∃ r ∈ J, r '' C i = C (i+1)) :
    ∃ g ∈ J, g '' C 0 = C n := by
  induction n with
  | zero => exact ⟨1,J.one_mem,by simp⟩
  | succ n ih =>
    obtain ⟨g,hg,he⟩ := ih (fun i hi => hstep i (by omega))
    obtain ⟨r,hr,hre⟩ := hstep n (by omega)
    refine ⟨r*g,J.mul_mem hr hg,?_⟩
    rw [show (r*g) '' C 0 = r '' (g '' C 0) by
      rw [Set.image_image]; rfl,he,hre]

/-- A finite image chain also composes when each next step is available only after
its current set has been reached in the subgroup orbit. -/
theorem image_orbit_of_finite_chain_bootstrap {M : Type*} (J : Subgroup (Equiv.Perm M))
    (C : ℕ → Set M) (n : ℕ)
    (hstep : ∀ i < n, (∃ g ∈ J, g '' C 0 = C i) →
      ∃ r ∈ J, r '' C i = C (i+1)) :
    ∃ g ∈ J, g '' C 0 = C n := by
  induction n with
  | zero => exact ⟨1,J.one_mem,by simp⟩
  | succ n ih =>
    obtain ⟨g,hg,he⟩ := ih (fun i hi => hstep i (by omega))
    obtain ⟨r,hr,hre⟩ := hstep n (by omega) ⟨g,hg,he⟩
    refine ⟨r*g,J.mul_mem hr hg,?_⟩
    rw [show (r*g) '' C 0 = r '' (g '' C 0) by
      rw [Set.image_image]; rfl,he,hre]
/-- A finite boundary set containing the two endpoints has an increasing enumeration
whose first and last entries are those endpoints. -/
theorem exists_ordered_unit_boundaries (s : Finset ℝ) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (hb : ∀ t ∈ s, t ∈ Icc (0:ℝ) 1) :
    ∃ k : ℕ, ∃ B : Fin (k+2) ↪o ℝ,
      B 0 = 0 ∧ B (Fin.last (k+1)) = 1 ∧ Set.range B = (s : Set ℝ) := by
  classical
  have hs : ({0,1} : Finset ℝ) ⊆ s := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have hn : 2 ≤ s.card := by simpa using Finset.card_le_card hs
  let k := s.card-2
  have hk : s.card = k+2 := by dsimp [k]; omega
  let B : Fin (k+2) ↪o ℝ := s.orderEmbOfFin hk
  have hr : Set.range B = (s : Set ℝ) := Finset.range_orderEmbOfFin s hk
  have hm (i : Fin (k+2)) : B i ∈ s := Finset.orderEmbOfFin_mem s hk i
  refine ⟨k,B,?_,?_,hr⟩
  · have hz : (0:ℝ) ∈ Set.range B := by rw [hr]; exact h0
    obtain ⟨j,hj⟩ := hz
    have hle := B.monotone (Fin.zero_le j)
    rw [hj] at hle
    exact le_antisymm hle (hb _ (hm 0)).1
  · have hz : (1:ℝ) ∈ Set.range B := by rw [hr]; exact h1
    obtain ⟨j,hj⟩ := hz
    have hle := B.monotone (Fin.le_last j)
    rw [hj] at hle
    exact le_antisymm (hb _ (hm (Fin.last (k+1)))).2 hle

/-- Each interior member of a finite unit-interval boundary set can be isolated between
its immediate preceding and following boundaries. -/
theorem isolate_finite_unit_event (s : Finset ℝ) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (hb : ∀ t ∈ s, t ∈ Icc (0:ℝ) 1) (e : ℝ) (he : e ∈ s) (heint : e ∈ Ioo (0:ℝ) 1) :
    ∃ l r : ℝ, 0 ≤ l ∧ r ≤ 1 ∧ l < e ∧ e < r ∧
      ∀ t ∈ Ioo l r, t ∈ s → t=e := by
  obtain ⟨k,B,hB0,hB1,hBrange⟩ := exists_ordered_unit_boundaries s h0 h1 hb
  have hr : e ∈ Set.range B := by rw [hBrange]; exact he
  obtain ⟨j,hj⟩ := hr
  have hj0 : 0 < j.val := by
    have hlt : B 0 < B j := by rw [hB0,hj]; exact heint.1
    exact B.lt_iff_lt.mp hlt
  have hj1 : j.val < k+1 := by
    have hlt : B j < B (Fin.last (k+1)) := by rw [hj,hB1]; exact heint.2
    exact B.lt_iff_lt.mp hlt
  have hmem (i : Fin (k+2)) : B i ∈ s := by
    change B i ∈ (s : Set ℝ)
    rw [← hBrange]
    exact mem_range_self i
  let p : Fin (k+2) := ⟨j.val-1,by omega⟩
  let q : Fin (k+2) := ⟨j.val+1,by omega⟩
  refine ⟨B p,B q,(hb _ (hmem p)).1,(hb _ (hmem q)).2,?_,?_,?_⟩
  · rw [← hj]
    exact B.strictMono (by change j.val-1 < j.val; omega)
  · rw [← hj]
    exact B.strictMono (by change j.val < j.val+1; omega)
  · intro t ht htS
    have htR : t ∈ Set.range B := by rw [hBrange]; exact htS
    obtain ⟨i,rfl⟩ := htR
    have hl := B.lt_iff_lt.mp ht.1
    have hr := B.lt_iff_lt.mp ht.2
    change j.val-1 < i.val at hl
    change i.val < j.val+1 at hr
    have hi : i=j := Fin.ext (by omega)
    subst i
    exact hj
variable {ι M N : Type*} [Fintype ι]
  [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousSMul ℝ M]
  [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsCrystallographic] [P.IsReduced]

/-- If every point of a closed parameter interval is regular, its two endpoints
have exactly the same actual wall-side pattern. -/
theorem sameChamber_lineMap_on_regular_closed_interval (x y : M) (u v : ℝ) (huv : u ≤ v)
    (hreg : ∀ t ∈ Icc u v, AffineRegular P (AffineMap.lineMap x y t)) :
    SameAffineChamber P (AffineMap.lineMap x y u) (AffineMap.lineMap x y v) := by
  intro a n
  have he := (lineValue_side_const (P.coroot' a x) (P.coroot' a y) (n:ℝ) u v huv
    (fun t ht => by
      simpa only [affineRootWall,Set.mem_setOf_eq,← coroot_lineMap] using hreg t ht a n)).1
  simpa only [coroot_lineMap] using he

/-- A generic actual segment joins its endpoint chambers by the subgroup generated by
its crossed reflections. This simultaneously supports global and local galleries. -/
theorem generic_segment_chamber_orbit_bootstrap
    (hc : ∀ a : ι, Continuous (P.coroot' a)) (J : Subgroup (Equiv.Perm M))
    (x y : M) (hx : AffineRegular P x) (hy : AffineRegular P y)
    (hgeneric : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a : ι, ∀ n : ℤ, ∀ b : ι, ∀ m : ℤ,
      AffineMap.lineMap x y t ∈ affineRootWall P a n →
      AffineMap.lineMap x y t ∈ affineRootWall P b m →
      affineRootWall P b m = affineRootWall P a n)
    (hallowed : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z : M, ∀ a : ι, ∀ n : ℤ,
      AffineRegular P z → IncidentWall P z a n →
      (∃ g ∈ J, g '' affineChamber P x = affineChamber P z) →
      AffineMap.lineMap x y t ∈ affineRootWall P a n → reflection P a n ∈ J) :
    ∃ g ∈ J, g '' affineChamber P x = affineChamber P y := by
  classical
  let A : ι → ℝ := fun a => P.coroot' a x
  let D : ι → ℝ := fun a => P.coroot' a y
  let S := crossingBoundaries A D
  obtain ⟨k,B,hB0,hB1,hBrange⟩ := exists_ordered_unit_boundaries S
    (by simp [S,crossingBoundaries]) (by simp [S,crossingBoundaries])
    (crossingBoundaries_mem_Icc A D hx)
  have hBmem (i : Fin (k+2)) : B i ∈ S := by
    change B i ∈ (S : Set ℝ)
    rw [← hBrange]
    exact mem_range_self i
  have hbounds (i : Fin (k+2)) : B i ∈ Icc (0:ℝ) 1 :=
    crossingBoundaries_mem_Icc A D hx _ (hBmem i)
  let mid (i : Fin (k+1)) := (B ⟨i.val,Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ + B ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩) / 2
  have hmid (i : Fin (k+1)) :
      B ⟨i.val,Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ < mid i ∧ mid i < B ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ := by
    have hb : B ⟨i.val,Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ < B ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ :=
      B.strictMono (by change i.val < i.val+1; omega)
    dsimp [mid]
    constructor <;> linarith
  have hgap (i : Fin (k+1)) : ∀ t ∈ Ioo (B ⟨i.val,Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩) (B ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩),
      t ∉ crossingTimes A D := by
    intro t ht htc
    have htS : t ∈ (S : Set ℝ) := by simp [S,crossingBoundaries,htc]
    rw [← hBrange] at htS
    obtain ⟨j,rfl⟩ := htS
    have hleft := B.lt_iff_lt.mp ht.1
    have hright := B.lt_iff_lt.mp ht.2
    change i.val < j.val at hleft
    change j.val < i.val+1 at hright
    omega
  let γ : ℝ → M := AffineMap.lineMap x y
  let C (i : ℕ) : Set M := if hi : i < k+1 then affineChamber P (γ (mid ⟨i,hi⟩)) else ∅
  have hC (i : ℕ) (hi : i < k+1) : C i = affineChamber P (γ (mid ⟨i,hi⟩)) := by
    dsimp only [C]
    rw [dif_pos hi]
  have hfirst : C 0 = affineChamber P x := by
    rw [hC 0 (by omega)]
    have hm := hmid (0 : Fin (k+1))
    have hm0 : 0 < mid 0 := by simpa only [Fin.val_zero,Fin.mk_zero,hB0] using hm.1
    have hs := sameChamber_lineMap_on_regular_closed_interval P x y 0 (mid 0) hm0.le (by
      intro t ht
      by_cases ht0 : t = 0
      · subst t
        simpa using hx
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have htgap : t ∈ Ioo (B 0) (B ⟨1,by omega⟩) := by
          rw [hB0]
          exact ⟨htpos,lt_of_le_of_lt ht.2 hm.2⟩
        exact regular_lineMap_of_not_crossing P hx t
          ⟨htpos,lt_of_lt_of_le htgap.2 (hbounds ⟨1,by omega⟩).2⟩
          (hgap 0 t htgap))
    simpa only [γ,AffineMap.lineMap_apply_zero,Fin.mk_zero] using (affineChamber_eq_of_same P hs).symm
  have hlast : C k = affineChamber P y := by
    rw [hC k (by omega)]
    let i : Fin (k+1) := Fin.last k
    have hm := hmid i
    have hm1 : mid i < 1 := by
      have hh : mid i < B (Fin.last (k+1)) := hm.2
      rwa [hB1] at hh
    have hs := sameChamber_lineMap_on_regular_closed_interval P x y (mid i) 1 hm1.le (by
      intro t ht
      by_cases ht1 : t = 1
      · subst t
        simpa using hy
      · have htlt : t < 1 := lt_of_le_of_ne ht.2 ht1
        have htgap : t ∈ Ioo (B ⟨k,by omega⟩) (B (Fin.last (k+1))) := by
          rw [hB1]
          exact ⟨lt_of_lt_of_le hm.1 ht.1,htlt⟩
        exact regular_lineMap_of_not_crossing P hx t
          ⟨lt_of_le_of_lt (hbounds ⟨k,by omega⟩).1 htgap.1,htlt⟩
          (hgap i t htgap))
    have hh := affineChamber_eq_of_same P hs
    simpa only [γ,i,AffineMap.lineMap_apply_one,Fin.last] using hh
  have hstep : ∀ j < k, (∃ g ∈ J, g '' C 0 = C j) →
      ∃ r ∈ J, r '' C j = C (j+1) := by
    intro j hj horbit
    let i : Fin (k+1) := ⟨j,by omega⟩
    let i' : Fin (k+1) := ⟨j+1,by omega⟩
    let l := B ⟨j,by omega⟩
    let e := B ⟨j+1,by omega⟩
    let r := B ⟨j+2,by omega⟩
    have he0 : 0 < e := by
      rw [← hB0]
      exact B.strictMono (by change 0 < j+1; omega)
    have he1 : e < 1 := by
      rw [← hB1]
      exact B.strictMono (by change j+1 < k+1; omega)
    have heC : e ∈ crossingTimes A D := by
      have heS := hBmem ⟨j+1,by omega⟩
      simp only [S,crossingBoundaries,Finset.mem_insert] at heS
      rcases heS with hz | ho | he
      · exact False.elim ((ne_of_gt he0) hz)
      · exact False.elim ((ne_of_lt he1) ho)
      · exact he
    obtain ⟨_,a,n,han⟩ := (mem_crossingTimes A D hx e).mp heC
    have hwall : γ e ∈ affineRootWall P a n := by
      simpa only [affineRootWall,Set.mem_setOf_eq,γ,coroot_lineMap,A,D] using han
    have honly : ∀ t ∈ Ioo l r, t ∈ crossingTimes A D → t=e := by
      intro t ht htc
      have htS : t ∈ (S : Set ℝ) := by simp [S,crossingBoundaries,htc]
      rw [← hBrange] at htS
      obtain ⟨q,rfl⟩ := htS
      have hleft := B.lt_iff_lt.mp ht.1
      have hright := B.lt_iff_lt.mp ht.2
      change j < q.val at hleft
      change q.val < j+2 at hright
      have hqval : q.val = j+1 := by omega
      have hq : q = (⟨j+1,by omega⟩ : Fin (k+2)) := Fin.ext hqval
      rw [hq]
    obtain ⟨hreg,hi⟩ := incidentWall_of_single_event P hx l r e (mid i)
      (hbounds ⟨j,by omega⟩).1 (hbounds ⟨j+2,by omega⟩).2
      (hmid i).1 (hmid i).2 (by exact lt_trans (hmid i').1 (hmid i').2)
      honly a n hwall (fun b m hb => hgeneric e ⟨he0,he1⟩ a n b m hwall hb)
    have hcur : ∃ g ∈ J, g '' affineChamber P x = affineChamber P (γ (mid i)) := by
      obtain ⟨g,hg,he⟩ := horbit
      rw [hfirst,hC j (by omega)] at he
      exact ⟨g,hg,he⟩
    refine ⟨reflection P a n,hallowed e ⟨he0,he1⟩ (γ (mid i)) a n hreg hi hcur hwall,?_⟩
    rw [hC j (by omega),hC (j+1) (by omega),affineRootReflection_image_chamber]
    exact single_event_chamber_reflection P hc hx l r e (mid i) (mid i')
      (hbounds ⟨j,by omega⟩).1 (hbounds ⟨j+2,by omega⟩).2
      (hmid i).1 (hmid i).2 (hmid i').1 (hmid i').2 honly a n hwall
      (fun b m hb => hgeneric e ⟨he0,he1⟩ a n b m hwall hb)
  obtain ⟨g,hg,he⟩ := image_orbit_of_finite_chain_bootstrap J C k hstep
  exact ⟨g,hg,by simpa only [hfirst,hlast] using he⟩
/-- If all actual crossed reflections already belong to a subgroup, a generic segment
joins its endpoint chambers inside that subgroup orbit. -/
theorem generic_segment_chamber_orbit
    (hc : ∀ a : ι, Continuous (P.coroot' a)) (J : Subgroup (Equiv.Perm M))
    (x y : M) (hx : AffineRegular P x) (hy : AffineRegular P y)
    (hgeneric : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a : ι, ∀ n : ℤ, ∀ b : ι, ∀ m : ℤ,
      AffineMap.lineMap x y t ∈ affineRootWall P a n →
      AffineMap.lineMap x y t ∈ affineRootWall P b m →
      affineRootWall P b m = affineRootWall P a n)
    (hallowed : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a : ι, ∀ n : ℤ,
      AffineMap.lineMap x y t ∈ affineRootWall P a n → reflection P a n ∈ J) :
    ∃ g ∈ J, g '' affineChamber P x = affineChamber P y := by
  apply generic_segment_chamber_orbit_bootstrap P hc J x y hx hy hgeneric
  intro t ht z a n hreg hi hg hwall
  exact hallowed t ht a n hwall
/-- Every actual wall crossed by a generic segment is incident to some actual regular chamber.
This extracts the geometric event needed to bootstrap generation by one base chamber's walls. -/
theorem incident_chamber_of_generic_segment_event
    (x y : M) (hx : AffineRegular P x)
    (hgeneric : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a : ι, ∀ n : ℤ, ∀ b : ι, ∀ m : ℤ,
      AffineMap.lineMap x y t ∈ affineRootWall P a n →
      AffineMap.lineMap x y t ∈ affineRootWall P b m →
      affineRootWall P b m = affineRootWall P a n)
    (e : ℝ) (he : e ∈ Ioo (0:ℝ) 1) (a : ι) (n : ℤ)
    (hwall : AffineMap.lineMap x y e ∈ affineRootWall P a n) :
    ∃ z : M, AffineRegular P z ∧ IncidentWall P z a n := by
  let A : ι → ℝ := fun b => P.coroot' b x
  let D : ι → ℝ := fun b => P.coroot' b y
  let S := crossingBoundaries A D
  have heC : e ∈ crossingTimes A D := by
    apply (mem_crossingTimes A D hx e).mpr
    refine ⟨he,a,n,?_⟩
    simpa only [affineRootWall,Set.mem_setOf_eq,coroot_lineMap,A,D] using hwall
  obtain ⟨l,r,hl,hr,hle,her,honly⟩ := isolate_finite_unit_event S
    (by simp [S,crossingBoundaries]) (by simp [S,crossingBoundaries])
    (crossingBoundaries_mem_Icc A D hx) e (by simp [S,crossingBoundaries,heC]) he
  let u := (l+e)/2
  have hu : l < u := by dsimp [u]; linarith
  have hue : u < e := by dsimp [u]; linarith
  refine ⟨AffineMap.lineMap x y u,?_⟩
  exact incidentWall_of_single_event P hx l r e u hl hr hu hue her
    (fun t ht htc => honly t ht (by
      change t ∈ insert 0 (insert 1 (crossingTimes A D))
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem htc)))
    a n hwall (fun b m hb => hgeneric e he a n b m hwall hb)
end BGG.RootAffine



