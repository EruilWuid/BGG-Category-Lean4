import BGG.Weight.RootPairingLength
import BGG.Verma.NonintegralDominant
import BGG.Weight.RootCosetStabilizerTheorem
import BGG.Weight.RootCosetRhoShift
import BGG.Jantzen.PositiveWalls

/-! The genuine integral-subsystem length and its positive-wall count at arbitrary regular antidominant weights. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling BGG.Weight
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Every actual root-lattice vector has integer values on every actual coroot. -/
theorem rootLattice_coroot_integer (a : H.root) {x : H →ₗ[K] K} (hx : x∈rootLattice H) :
    ∃ z : ℤ, x ((rootSystem H).coroot a)=(z:K) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨b,rfl⟩ := hx
    refine ⟨(rootSystem H).pairingIn ℤ b a,?_⟩
    exact ((rootSystem H).algebraMap_pairingIn ℤ b a).symm
  | zero => exact ⟨0,by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨m,hm⟩ := ihx
    obtain ⟨n,hn⟩ := ihy
    exact ⟨m+n,by simp only [LinearMap.add_apply,hm,hn,Int.cast_add]⟩
  | neg x hx ih =>
    obtain ⟨m,hm⟩ := ih
    exact ⟨-m,by simp only [LinearMap.neg_apply,hm,Int.cast_neg]⟩

/-- Integrality of a root coroot-value depends only on the original root-lattice coset. -/
theorem integralRoot_iff_of_sub_mem_rootLattice (ξ η : H →ₗ[K] K)
    (h : η-ξ∈rootLattice H) (a : H.root) : IntegralRoot H η a ↔ IntegralRoot H ξ a := by
  obtain ⟨z,hz⟩ := rootLattice_coroot_integer H a h
  change η ((rootSystem H).coroot a)-ξ ((rootSystem H).coroot a)=(z:K) at hz
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n-z,?_⟩
    push_cast
    linear_combination hn-hz
  · rintro ⟨n,hn⟩
    refine ⟨n+z,?_⟩
    push_cast
    linear_combination hn+hz

/-- The arbitrary-weight regular antidominance condition, with no integrality assumed. -/
def ShiftedRegularAntidominant (lam : H →ₗ[K] K) : Prop :=
  ∀ a : H.root, Δ.IsPos a → ∀ z : ℤ,
    (lam+Center.rho H Δ) ((rootSystem H).coroot a)=(z:K) → z<0

/-- On actual integral roots, positive shifted values detect exactly the negative roots. -/
theorem shiftedRegularAntidominant_positive_value_iff (lam : H →ₗ[K] K)
    (hlam : ShiftedRegularAntidominant H Δ lam)
    (a : {a : H.root // IntegralRoot H (lam+Center.rho H Δ) a}) :
    (∃ n : ℕ, 0<n ∧ (lam+Center.rho H Δ) ((rootSystem H).coroot a.val)=(n:K)) ↔
      ¬ (integralAmbientBase H Δ (lam+Center.rho H Δ)).IsPos a := by
  rw [integralAmbientBase_isPos_iff]
  constructor
  · rintro ⟨n,hn,he⟩ hp
    have hz := hlam a hp (n:ℤ) (by simpa using he)
    omega
  · intro hn
    let P := rootSystem H
    letI : InvolutiveNeg H.root := P.indexNeg
    have hp : Δ.IsPos (-a.val) := (RootPairing.Base.IsPos.neg_iff_not Δ a.val).mpr hn
    obtain ⟨z,hz⟩ := a.property
    have hneg : (lam+Center.rho H Δ) ((rootSystem H).coroot (-a.val))=(-z:K) := by
      change (lam+Center.rho H Δ) (P.coroot (P.reflectionPerm a.val a.val))=_
      rw [RootPairing.coroot_reflectionPerm,RootPairing.coreflection_apply_self,map_neg,hz]
    have hzpos : 0<z := by
      have ht := hlam (-a.val) hp (-z) (by simpa using hneg)
      omega
    exact ⟨z.toNat,by omega,by rw [hz]; norm_cast; exact (Int.toNat_of_nonneg hzpos.le).symm⟩

/-- The unique subsystem Weyl element with the same actual weight action as a genuine integral-group element. -/
def integralSubsystemElement (ξ : H →ₗ[K] K) (g : integralReflectionGroup H ξ) :
    (integralRootPairing H ξ).weylGroup :=
  (Verma.integralReflectionGroup_weight_action H ξ g.val g.property).choose

/-- The subsystem element realizes precisely the original actual automorphism. -/
theorem integralSubsystemElement_weightEquiv (ξ : H →ₗ[K] K) (g : integralReflectionGroup H ξ) :
    (integralSubsystemElement H ξ g).val.weightEquiv=g.val.weightEquiv :=
  (Verma.integralReflectionGroup_weight_action H ξ g.val g.property).choose_spec

/-- True minimum length in the integral subsystem base, transported through the actual faithful action. -/
def integralSubsystemLength (ξ : H →ₗ[K] K) (g : integralReflectionGroup H ξ) : ℕ :=
  BGG.RootWords.length (integralRootPairing H ξ) (integralAmbientBase H Δ ξ)
    (integralSubsystemElement H ξ g)

/-- Evaluate the integral simple-root letters as actual original root automorphisms. -/
def integralSimpleWord (ξ : H →ₗ[K] K)
    (a : List (integralAmbientBase H Δ ξ).support) : (rootSystem H).Aut :=
  (a.map (fun i => RootPairing.Equiv.reflection (rootSystem H) i.val.val)).prod

/-- Original and subsystem simple words have exactly the same actual weight equivalence. -/
theorem integralSimpleWord_weightEquiv (ξ : H →ₗ[K] K)
    (a : List (integralAmbientBase H Δ ξ).support) :
    (integralSimpleWord H Δ ξ a).weightEquiv=
      (BGG.RootWords.word (integralRootPairing H ξ) (integralAmbientBase H Δ ξ) a).val.weightEquiv := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    change RootPairing.Equiv.weightHom (rootSystem H)
      (RootPairing.Equiv.reflection (rootSystem H) i.val.val * integralSimpleWord H Δ ξ a)=
      RootPairing.Equiv.weightHom (integralRootPairing H ξ)
        ((BGG.RootWords.simple (integralRootPairing H ξ) (integralAmbientBase H Δ ξ) i).val *
          (BGG.RootWords.word (integralRootPairing H ξ) (integralAmbientBase H Δ ξ) a).val)
    simp only [map_mul,RootPairing.Equiv.weightHom_apply]
    rw [ih]
    rfl

/-- The transported length is attained and is minimal among actual original integral simple words. -/
theorem exists_minimal_integralSimpleWord (ξ : H →ₗ[K] K) (g : integralReflectionGroup H ξ) :
    ∃ a : List (integralAmbientBase H Δ ξ).support,
      integralSimpleWord H Δ ξ a=g.val ∧ a.length=integralSubsystemLength H Δ ξ g ∧
      ∀ b : List (integralAmbientBase H Δ ξ).support,
        integralSimpleWord H Δ ξ b=g.val → a.length≤b.length := by
  let P := integralRootPairing H ξ
  let B := integralAmbientBase H Δ ξ
  let w := integralSubsystemElement H ξ g
  obtain ⟨a,ha,hl⟩ := BGG.RootWords.exists_length_word P B w
  have hag : integralSimpleWord H Δ ξ a=g.val := by
    apply RootPairing.Equiv.weightHom_injective (rootSystem H)
    change (integralSimpleWord H Δ ξ a).weightEquiv=g.val.weightEquiv
    rw [integralSimpleWord_weightEquiv,ha]
    exact integralSubsystemElement_weightEquiv H ξ g
  refine ⟨a,hag,hl,?_⟩
  intro b hb
  have hbw : BGG.RootWords.word P B b=w := by
    apply Subtype.ext
    apply RootPairing.Equiv.weightHom_injective P
    change (BGG.RootWords.word P B b).val.weightEquiv=w.val.weightEquiv
    rw [← integralSimpleWord_weightEquiv, hb, integralSubsystemElement_weightEquiv]
  rw [hl,← hbw]
  exact BGG.RootWords.length_le_word P B b

/-- Convert the book's unshifted root-coset element to the actual shifted integral group. -/
def shiftedIntegralGroupElement (lam : H →ₗ[K] K) (g : rootCosetStabilizer H lam) :
    integralReflectionGroup H (lam+Center.rho H Δ) :=
  ⟨g.val,by rw [integralReflectionGroup_eq_rootCosetStabilizer H,rootCosetStabilizer_add_rho H Δ]; exact g.property⟩

/-- The book's length on its genuine unshifted root-coset stabilizer. -/
def rootCosetWeylLength (lam : H →ₗ[K] K) (g : rootCosetStabilizer H lam) : ℕ :=
  integralSubsystemLength H Δ (lam+Center.rho H Δ) (shiftedIntegralGroupElement H Δ lam g)

/-- Positive walls of an arbitrary regular antidominant orbit correspond to actual subsystem inverse inversions. -/
def positiveWallIntegralInversionEquiv (lam : H →ₗ[K] K)
    (hlam : ShiftedRegularAntidominant H Δ lam) (g : rootCosetStabilizer H lam) :
    PositiveWall H Δ (Center.dotAction H Δ g.val lam) ≃
      {a : {a : H.root // IntegralRoot H (lam+Center.rho H Δ) a} //
        a∈BGG.RootWords.inversions (integralRootPairing H (lam+Center.rho H Δ))
          (integralAmbientBase H Δ (lam+Center.rho H Δ))
          (integralSubsystemElement H (lam+Center.rho H Δ)
            (shiftedIntegralGroupElement H Δ lam g))⁻¹} := by
  let ξ := lam+Center.rho H Δ
  let η := Center.dotAction H Δ g.val lam
  let P := integralRootPairing H ξ
  let B := integralAmbientBase H Δ ξ
  let u := shiftedIntegralGroupElement H Δ lam g
  let w := integralSubsystemElement H ξ u
  have hw : w.val.weightEquiv=g.val.weightEquiv := integralSubsystemElement_weightEquiv H ξ u
  have hgξ : g.val∈rootCosetStabilizer H ξ := by
    rw [rootCosetStabilizer_add_rho H Δ]
    exact g.property
  have hsame (a : H.root) : IntegralRoot H (η+Center.rho H Δ) a ↔ IntegralRoot H ξ a := by
    apply integralRoot_iff_of_sub_mem_rootLattice H
    simpa only [η,Center.dotAction,sub_add_cancel] using hgξ.2
  have hvalue (a : {a : H.root // IntegralRoot H ξ a}) :
      (η+Center.rho H Δ) ((rootSystem H).coroot a.val)=
        P.coroot' (P.weylGroupToPerm w⁻¹ a) ξ := by
    have he := BGG.RootWords.coroot_smul P w ξ a
    change P.coroot' a (w.val.weightEquiv ξ)=_ at he
    rw [hw] at he
    change (g.val.weightEquiv ξ) ((rootSystem H).coroot a.val)=_ at he
    simpa only [η,Center.dotAction,sub_add_cancel] using he
  have hiff (a : {a : H.root // IntegralRoot H ξ a}) :
      a∈BGG.RootWords.inversions P B w⁻¹ ↔
        Δ.IsPos a.val ∧ ∃ n : ℕ, 0<n ∧
          (η+Center.rho H Δ) ((rootSystem H).coroot a.val)=(n:K) := by
    rw [BGG.RootWords.mem_inversions,integralAmbientBase_isPos_iff]
    rw [hvalue]
    exact and_congr_right fun _ =>
      (shiftedRegularAntidominant_positive_value_iff H Δ lam hlam (P.weylGroupToPerm w⁻¹ a)).symm
  refine
    { toFun := fun a =>
        ⟨⟨a.val.val,(hsame a.val.val).mp ⟨(a.property.choose:ℤ),by simpa using a.property.choose_spec.2⟩⟩,
          (hiff _).mpr ⟨a.val.property,a.property⟩⟩
      invFun := fun a => ⟨⟨a.val.val,((hiff a.val).mp a.property).1⟩,((hiff a.val).mp a.property).2⟩
      left_inv := fun a => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun a => by apply Subtype.ext; apply Subtype.ext; rfl }

/-- Humphreys 5.3: the positive-wall count is the true subsystem length for arbitrary regular antidominant weights. -/
theorem card_positiveWall_eq_rootCosetWeylLength (lam : H →ₗ[K] K)
    (hlam : ShiftedRegularAntidominant H Δ lam) (g : rootCosetStabilizer H lam) :
    Fintype.card (PositiveWall H Δ (Center.dotAction H Δ g.val lam))=rootCosetWeylLength H Δ lam g := by
  rw [Fintype.card_congr (positiveWallIntegralInversionEquiv H Δ lam hlam g),Fintype.card_coe]
  exact (BGG.RootWords.length_eq_card_inverse_inversions _ _ _).symm

end BGG.Jantzen.Deformation
