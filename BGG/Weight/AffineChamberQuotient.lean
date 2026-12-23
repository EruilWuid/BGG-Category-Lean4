import BGG.Weight.AffineGroupAction

/-! The actual quotient of regular weights by their full integer-wall side patterns. -/
noncomputable section
namespace BGG.RootAffine
variable {ι M N : Type*}
  [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsCrystallographic]

/-- Actual affine regular points, retaining their regularity proofs. -/
def RegularPoint := {x : M // AffineRegular P x}

/-- Full wall-side equivalence on the actual regular locus. -/
def chamberSetoid : Setoid (RegularPoint P) where
  r x y := SameAffineChamber P x.val y.val
  iseqv := ⟨fun x => sameAffineChamber_refl P x.val,
    fun h => sameAffineChamber_symm P h,
    fun h k => sameAffineChamber_trans P h k⟩

/-- Actual chambers as equivalence classes of regular points. -/
def Chamber := Quotient (chamberSetoid P)

/-- The chamber represented by an actual regular point. -/
def chamberOf (x : RegularPoint P) : Chamber P := Quotient.mk _ x

/-- Equality in the quotient means precisely equality of all strict wall sides. -/
theorem chamberOf_eq_iff (x y : RegularPoint P) :
    chamberOf P x = chamberOf P y ↔ SameAffineChamber P x.val y.val :=
  Quotient.eq

/-- The quotient chamber equality is exactly equality of the actual chamber subsets. -/
theorem chamberOf_eq_iff_seteq (x y : RegularPoint P) :
    chamberOf P x = chamberOf P y ↔ affineChamber P x.val = affineChamber P y.val := by
  rw [chamberOf_eq_iff]
  constructor
  · exact affineChamber_eq_of_same P
  · intro h
    have hx : x.val ∈ affineChamber P y.val := by
      rw [← h]
      exact mem_affineChamber_self P x.property
    exact sameAffineChamber_symm P hx.2

/-- The generated group acts on the actual regular locus. -/
def regularAction (g : group P) (x : RegularPoint P) : RegularPoint P :=
  ⟨g.val x.val, (group_affineRegular_iff P g.val g.property x.val).mpr x.property⟩

/-- The action descends to the actual full-side quotient. -/
def chamberAction (g : group P) : Chamber P → Chamber P :=
  Quotient.map (regularAction P g) (fun x y h =>
    (group_sameAffineChamber_iff P g.val g.property x.val y.val).mpr h)

/-- The descended action satisfies the identity and multiplication laws. -/
instance chamberMulAction : MulAction (group P) (Chamber P) where
  smul := chamberAction P
  one_smul q := Quotient.inductionOn q (fun x => by
    apply congrArg (chamberOf P)
    apply Subtype.ext
    rfl)
  mul_smul g h q := Quotient.inductionOn q (fun x => by
    apply congrArg (chamberOf P)
    apply Subtype.ext
    rfl)

/-- The actual quotient action has the expected value on a regular representative. -/
theorem smul_chamberOf (g : group P) (x : RegularPoint P) :
    g • chamberOf P x = chamberOf P (regularAction P g x) := rfl

/-- An oriented integer root wall defines a Boolean side on actual chambers. -/
def wallSide (a : ι) (n : ℤ) : Chamber P → Bool :=
  Quotient.lift (fun x : RegularPoint P => decide (P.coroot' a x.val < (n : ℝ)))
    (fun x y h => by simpa only [decide_eq_decide] using h a n)

/-- The lifted side is the actual strict coroot inequality at a regular representative. -/
theorem wallSide_apply (a : ι) (n : ℤ) (x : RegularPoint P) :
    wallSide P a n (chamberOf P x) = decide (P.coroot' a x.val < (n : ℝ)) := rfl

/-- Equality of lifted wall sides is precisely equivalence of the actual inequalities. -/
theorem wallSide_eq_iff (a : ι) (n : ℤ) (x y : RegularPoint P) :
    wallSide P a n (chamberOf P x) = wallSide P a n (chamberOf P y) ↔
      (P.coroot' a x.val < (n : ℝ) ↔ P.coroot' a y.val < (n : ℝ)) := by
  simp only [wallSide_apply, decide_eq_decide]

/-- A permutation label uses one chosen actual root-wall presentation if it is a
root reflection; all other labels have constant side. No presentation independence
of an oriented side is claimed or needed. -/
def reflectionSide (t : Equiv.Perm M) : Chamber P → Bool := by
  classical
  exact if ht : ∃ a n, t = reflection P a n then
    wallSide P ht.choose ht.choose_spec.choose else fun _ => false

/-- A genuine reflection label has a single chosen wall presentation for all chambers. -/
theorem reflectionSide_of_repr (t : Equiv.Perm M) (ht : ∃ a n, t = reflection P a n) :
    ∃ a n, t = reflection P a n ∧ reflectionSide P t = wallSide P a n := by
  classical
  refine ⟨ht.choose,ht.choose_spec.choose,ht.choose_spec.choose_spec,?_⟩
  simp only [reflectionSide, dif_pos ht]

/-- Non-reflection permutation labels have constant false side. -/
theorem reflectionSide_of_not_repr (t : Equiv.Perm M)
    (ht : ¬ ∃ a n, t = reflection P a n) : reflectionSide P t = fun _ => false := by
  classical
  simp only [reflectionSide, dif_neg ht]
end BGG.RootAffine
