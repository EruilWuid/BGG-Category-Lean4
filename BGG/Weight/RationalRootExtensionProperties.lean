import BGG.Weight.RationalRootExtension
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-! Reducedness and crystallographic Cartan integers survive the explicit rational-real extension. -/
noncomputable section
namespace BGG.Weight.RationalRootExtension
open Module
variable {ι I M N : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  (b : Basis I ℚ M) (P : RootPairing ι ℚ M N)

/-- The extended roots are the actual rational roots in real basis coordinates. -/
theorem extend_root (i : ι) :
    (extend b P).root i = coordinates b (P.root i) := rfl

/-- The products of opposite Cartan entries retain their rational values. -/
theorem extend_coxeterWeight (i j : ι) :
    (extend b P).coxeterWeight i j = (P.coxeterWeight i j : ℝ) := by
  simp only [RootPairing.coxeterWeight,extend_pairing,Rat.cast_mul]

/-- For finite root pairings, root-pair independence is unchanged by this real realization. -/
theorem extend_pair_linearIndependent_iff [Finite ι] (i j : ι) :
    LinearIndependent ℝ ![(extend b P).root i,(extend b P).root j] ↔
      LinearIndependent ℚ ![P.root i,P.root j] := by
  rw [(extend b P).linearIndependent_iff_coxeterWeight_ne_four,
    P.linearIndependent_iff_coxeterWeight_ne_four,extend_coxeterWeight]
  have he : ((P.coxeterWeight i j : ℝ)=4) ↔ P.coxeterWeight i j=4 := by norm_cast
  exact not_congr he

/-- Reducedness is proved for the real root pairing, rather than assumed as an extension hypothesis. -/
instance extend_isReduced [Finite ι] [P.IsReduced] : (extend b P).IsReduced where
  eq_or_eq_neg i j h := by
    have hQ : ¬ LinearIndependent ℚ ![P.root i,P.root j] := by
      intro hli
      exact h ((extend_pair_linearIndependent_iff b P i j).mpr hli)
    rcases RootPairing.IsReduced.eq_or_eq_neg (P:=P) i j hQ with he|he
    · left
      simp only [extend_root,he]
    · right
      simp only [extend_root,he,map_neg]

/-- Each original integral Cartan entry supplies the integral witness after extension. -/
instance extend_isCrystallographic [P.IsCrystallographic] : (extend b P).IsCrystallographic where
  exists_value i j := by
    obtain ⟨n,hn⟩ := RootPairing.IsValuedIn.exists_value (P:=P) (S:=ℤ) i j
    refine ⟨n,?_⟩
    rw [extend_pairing]
    have he := congrArg (fun q : ℚ => (q:ℝ)) hn
    simpa using he

/-- The chosen integer-valued Cartan entries are exactly preserved, not just their real casts. -/
theorem extend_pairingIn_int [P.IsCrystallographic] (i j : ι) :
    (extend b P).pairingIn ℤ i j = P.pairingIn ℤ i j := by
  apply Int.cast_injective (α:=ℝ)
  have hR := (extend b P).algebraMap_pairingIn ℤ i j
  have hQ := P.algebraMap_pairingIn ℤ i j
  rw [extend_pairing] at hR
  have hQ' := congrArg (fun q : ℚ => (q:ℝ)) hQ
  simpa using hR.trans hQ'.symm


/-- The rational basis becomes the standard real coordinate basis. -/
theorem coordinates_basis (i : I) : coordinates b (b i) = Pi.basisFun ℝ I i := by
  ext j
  by_cases h : i=j
  · subst j
    simp [coordinates,Pi.basisFun_apply]
  · simp [coordinates,Pi.basisFun_apply,Finsupp.single_apply,Pi.single_apply,h,Ne.symm h]

/-- Rational scalar multiplication agrees with the corresponding real scalar multiplication. -/
theorem coordinates_smul_real (q : ℚ) (x : M) :
    coordinates b (q • x) = (q:ℝ) • coordinates b x := by
  ext i
  simp [coordinates,Algebra.smul_def]

/-- Every rational vector is carried into the real span of the extended roots. -/
theorem coordinates_mem_extend_rootSpan [P.IsRootSystem] (x : M) :
    coordinates b x ∈ (extend b P).rootSpan ℝ := by
  have hx : x ∈ P.rootSpan ℚ := by
    change x ∈ Submodule.span ℚ (Set.range P.root)
    rw [RootPairing.IsRootSystem.span_root_eq_top]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact Submodule.subset_span ⟨i,rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using ((extend b P).rootSpan ℝ).add_mem hx hy
  | smul q y _ hy =>
    rw [coordinates_smul_real]
    exact ((extend b P).rootSpan ℝ).smul_mem (q:ℝ) hy

/-- The extended roots span the whole real coordinate space. -/
theorem extend_rootSpan_eq_top [P.IsRootSystem] : (extend b P).rootSpan ℝ = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun ℝ I).span_eq]
  apply Submodule.span_le.mpr
  rintro v ⟨i,rfl⟩
  rw [← coordinates_basis b]
  exact coordinates_mem_extend_rootSpan b P (b i)

/-- For the finite real pairing the coroots also span, by the anisotropic span equivalence. -/
theorem extend_corootSpan_eq_top [Finite ι] [P.IsRootSystem] :
    (extend b P).corootSpan ℝ = ⊤ := by
  letI : Fintype ι := Fintype.ofFinite ι
  exact (extend b P).rootSpan_eq_top_iff.mp (extend_rootSpan_eq_top b P)

/-- Both spanning properties are established for the real extension. -/
instance extend_isRootSystem [Finite ι] [P.IsRootSystem] : (extend b P).IsRootSystem where
  span_root_eq_top := extend_rootSpan_eq_top b P
  span_coroot_eq_top := extend_corootSpan_eq_top b P

end BGG.Weight.RationalRootExtension
