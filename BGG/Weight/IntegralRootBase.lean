import BGG.Weight.IntegralRoots

/-! The integral-root base compatible with the original positive roots. -/
noncomputable section
namespace BGG.Weight
open Module LieAlgebra.IsKilling
open scoped Classical

/-- A rational functional avoiding all root hyperplanes determines a genuine root base. -/
def rootBaseOfHeight {ι K M N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (P : RootPairing ι K M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [Finite ι] (f : M →+ ℚ) (hf : ∀ a, f (P.root a) ≠ 0) : P.Base := by
  letI := P.indexNeg
  exact RootPairing.Base.mk' P (IsAddIndecomposable.baseOf P.root f)
    (P.linearIndepOn_root_baseOf f hf)
    (fun a => IsAddIndecomposable.mem_or_neg_mem_closure_baseOf P.root f a (hf a) (by simp))

/-- The constructed base has exactly the positive roots selected by its functional. -/
theorem rootBaseOfHeight_isPos_iff {ι K M N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (P : RootPairing ι K M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [Finite ι] (f : M →+ ℚ) (hf : ∀ a, f (P.root a) ≠ 0) (a : ι) :
    (rootBaseOfHeight P f hf).IsPos a ↔ 0 < f (P.root a) := by
  let B := rootBaseOfHeight P f hf
  have hforward (b : ι) (hb : B.IsPos b) : 0 < f (P.root b) := by
    apply hb.induction_on_add
    · intro c hc
      apply IsAddIndecomposable.subset P.root {i | 0 < f (P.root i)}
      simpa only [B,rootBaseOfHeight,RootPairing.Base.mk',Set.Finite.mem_toFinset,IsAddIndecomposable.baseOf] using hc
    · intro c d e he hc hd
      have hd' : 0 < f (P.root d) := by
        apply IsAddIndecomposable.subset P.root {i | 0 < f (P.root i)}
        simpa only [B,rootBaseOfHeight,RootPairing.Base.mk',Set.Finite.mem_toFinset,IsAddIndecomposable.baseOf] using hd
      rw [he,map_add]
      exact add_pos hc hd'
  constructor
  · exact hforward a
  · intro ha
    by_contra hn
    have hp := hforward _ ((RootPairing.Base.IsPos.neg_iff_not B a).mpr hn)
    change 0 < f (P.root (P.reflectionPerm a a)) at hp
    rw [RootPairing.root_reflectionPerm,RootPairing.reflection_apply_self,map_neg] at hp
    linarith

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Root height is the restriction of an actual rational-valued additive functional. -/
theorem exists_rational_root_height :
    ∃ f : (H →ₗ[K] K) →+ ℚ, ∀ a : H.root, f ((rootSystem H).root a) = (Δ.height a : ℚ) := by
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℚ (show (1 : K) ≠ 0 from one_ne_zero)
  let F : (H →ₗ[K] K) →ₗ[K] K := Δ.toWeightBasis.constr K (fun _ => 1)
  have hF (a : Δ.support) : F ((rootSystem H).root a) = 1 := by
    simpa only [F, ← Δ.toWeightBasis_apply a] using
      Module.Basis.constr_basis Δ.toWeightBasis K (fun _ => (1 : K)) a
  let f : (H →ₗ[K] K) →+ ℚ := g.toAddMonoidHom.comp F.toAddMonoidHom
  refine ⟨f, ?_⟩
  intro a
  obtain ⟨c,hc,-,he⟩ := Δ.exists_root_eq_sum_int a
  rw [Δ.height_eq_sum he, he, map_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro b hb
  change g (F (c b • (rootSystem H).root b)) = (c b : ℚ)
  rw [map_zsmul, map_zsmul, hF ⟨b,hb⟩, hg]
  simp

/-- Choose the height functional only after its values on every actual root were proved. -/
def rationalRootHeight : (H →ₗ[K] K) →+ ℚ := (exists_rational_root_height H Δ).choose

/-- The chosen functional has precisely the original integer root heights. -/
theorem rationalRootHeight_root (a : H.root) :
    rationalRootHeight H Δ ((rootSystem H).root a) = (Δ.height a : ℚ) :=
  (exists_rational_root_height H Δ).choose_spec a

/-- Restrict the height functional to the actual integral-root span. -/
def integralRootHeight (ξ : H →ₗ[K] K) :=
  (rationalRootHeight H Δ).comp
    (Submodule.span K (Set.range (integralRootPairing H ξ).root)).subtype.toAddMonoidHom

/-- Its values on integral roots remain the original heights. -/
theorem integralRootHeight_root (ξ : H →ₗ[K] K)
    (a : {a : H.root // IntegralRoot H ξ a}) :
    integralRootHeight H Δ ξ ((integralRootSystem H ξ).root a) = (Δ.height a : ℚ) :=
  rationalRootHeight_root H Δ a

/-- No root of the actual integral subsystem lies on the height hyperplane. -/
theorem integralRootHeight_ne_zero (ξ : H →ₗ[K] K)
    (a : {a : H.root // IntegralRoot H ξ a}) :
    integralRootHeight H Δ ξ ((integralRootSystem H ξ).root a) ≠ 0 := by
  rw [integralRootHeight_root]
  exact_mod_cast Δ.height_ne_zero a

/-- Indecomposable roots for the original height define the actual subsystem base. -/
def integralRootBase (ξ : H →ₗ[K] K) : (integralRootSystem H ξ).Base :=
  rootBaseOfHeight (integralRootSystem H ξ) (integralRootHeight H Δ ξ)
    (integralRootHeight_ne_zero H Δ ξ)

/-- Every root positive for the actual subsystem base is originally positive. -/
theorem integralRootBase_isPos_imp (ξ : H →ₗ[K] K)
    (a : {a : H.root // IntegralRoot H ξ a})
    (ha : (integralRootBase H Δ ξ).IsPos a) : Δ.IsPos a.val := by
  have h := (rootBaseOfHeight_isPos_iff (integralRootSystem H ξ)
    (integralRootHeight H Δ ξ) (integralRootHeight_ne_zero H Δ ξ) a).mp ha
  rw [integralRootHeight_root] at h
  exact_mod_cast h

/-- The integral subsystem's positive roots are exactly the original positive integral roots. -/
theorem integralRootBase_isPos_iff (ξ : H →ₗ[K] K)
    (a : {a : H.root // IntegralRoot H ξ a}) :
    (integralRootBase H Δ ξ).IsPos a ↔ Δ.IsPos a.val := by
  rw [integralRootBase,rootBaseOfHeight_isPos_iff,integralRootHeight_root]
  exact_mod_cast (Iff.rfl : (0 < Δ.height a.val) ↔ Δ.IsPos a.val)

/-- The same integral simple roots form a base in the original ambient root pairing. -/
def integralAmbientBase (ξ : H →ₗ[K] K) : (integralRootPairing H ξ).Base where
  support := (integralRootBase H Δ ξ).support
  linearIndepOn_root := by
    let f := (Submodule.span K (Set.range (integralRootPairing H ξ).root)).subtype
    exact (integralRootBase H Δ ξ).linearIndepOn_root.map_injOn f (Submodule.injective_subtype _).injOn
  linearIndepOn_coroot := by
    let f := (Submodule.span K (Set.range (integralRootPairing H ξ).coroot)).subtype
    exact (integralRootBase H Δ ξ).linearIndepOn_coroot.map_injOn f (Submodule.injective_subtype _).injOn
  root_mem_or_neg_mem a := by
    let f := (Submodule.span K (Set.range (integralRootPairing H ξ).root)).subtype.toAddMonoidHom
    have he : (AddSubmonoid.closure ((integralRootSystem H ξ).root ''
        (integralRootBase H Δ ξ).support)).map f = AddSubmonoid.closure
        ((integralRootPairing H ξ).root '' (integralRootBase H Δ ξ).support) := by
      rw [AddMonoidHom.map_mclosure,← Set.image_comp]
      rfl
    rcases (integralRootBase H Δ ξ).root_mem_or_neg_mem a with ha | ha
    · left
      rw [← he]
      exact ⟨_,ha,rfl⟩
    · right
      rw [← he]
      exact ⟨_,ha,rfl⟩
  coroot_mem_or_neg_mem a := by
    let f := (Submodule.span K (Set.range (integralRootPairing H ξ).coroot)).subtype.toAddMonoidHom
    have he : (AddSubmonoid.closure ((integralRootSystem H ξ).coroot ''
        (integralRootBase H Δ ξ).support)).map f = AddSubmonoid.closure
        ((integralRootPairing H ξ).coroot '' (integralRootBase H Δ ξ).support) := by
      rw [AddMonoidHom.map_mclosure,← Set.image_comp]
      rfl
    rcases (integralRootBase H Δ ξ).coroot_mem_or_neg_mem a with ha | ha
    · left
      rw [← he]
      exact ⟨_,ha,rfl⟩
    · right
      rw [← he]
      exact ⟨_,ha,rfl⟩

/-- Viewing the same roots in the full Cartan space leaves their base height unchanged. -/
theorem integralAmbientBase_height (ξ : H →ₗ[K] K)
    (a : {a : H.root // IntegralRoot H ξ a}) :
    (integralAmbientBase H Δ ξ).height a = (integralRootBase H Δ ξ).height a := by
  obtain ⟨c,_,_,he⟩ := (integralRootBase H Δ ξ).exists_root_eq_sum_int a
  have he' : (integralRootPairing H ξ).root a =
      ∑ j ∈ (integralAmbientBase H Δ ξ).support, c j • (integralRootPairing H ξ).root j := by
    have hh := congrArg Subtype.val he
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower] at hh
    refine (show (integralRootPairing H ξ).root a =
      ↑((integralRootSystem H ξ).root a) from rfl).trans (hh.trans ?_)
    apply Finset.sum_congr rfl
    intro j hj
    rfl
  rw [(integralAmbientBase H Δ ξ).height_eq_sum he',
    (integralRootBase H Δ ξ).height_eq_sum he]
  rfl

/-- Ambient integral-root positivity is exactly the original positive-root condition. -/
theorem integralAmbientBase_isPos_iff (ξ : H →ₗ[K] K)
    (a : {a : H.root // IntegralRoot H ξ a}) :
    (integralAmbientBase H Δ ξ).IsPos a ↔ Δ.IsPos a.val := by
  rw [RootPairing.Base.isPos_iff,integralAmbientBase_height]
  exact integralRootBase_isPos_iff H Δ ξ a

end BGG.Weight

