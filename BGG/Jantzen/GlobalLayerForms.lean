import BGG.Jantzen.GlobalRadical

/-! Actual symmetric nondegenerate contravariant forms on every global Jantzen subquotient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
namespace BGG.Jantzen.Deformation
open Module LieAlgebra.IsKilling BGG.Lie.RootTriangular IsLocalRing MulOpposite
open scoped Classical
attribute [local irreducible] form
attribute [local instance] Verma.lieRingModule Verma.lieModule
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)
local notation "R" => LocalRing K
local notation "π" => localParameter K
local notation "M" => LocalSpace H Δ μ
local notation "B" => form H Δ μ π
local notation "U" => UniversalEnvelopingAlgebra K L
/-- A named coefficient lattice keeps the actual lift type explicit. -/
abbrev GlobalLattice (i : ℕ) : Submodule R M := BGG.Jantzen.lattice (N := Module.Dual R M) B π i
local notation "T" => GlobalLattice H Δ μ
/-- The uniquely divided original form on the named actual lattice. -/
abbrev globalDividedForm (i : ℕ) : LinearMap.BilinForm R (T i) :=
  BGG.Jantzen.dividedForm B π (localParameter_irreducible K).ne_zero i
local notation "D" => globalDividedForm H Δ μ

/-- The genuine global U(g)-subquotient of consecutive reduced Jantzen terms. -/
abbrev ActualLayer (i : ℕ) := (reducedFiltration H Δ μ i) ⧸
  (reducedFiltration H Δ μ (i+1)).comap (reducedFiltration H Δ μ i).subtype

/-- Dividing on the actual integral lattice and evaluating the residue gives a K-bilinear form. -/
def globalResidueForm (i : ℕ) : LinearMap.BilinForm K (T i) where
  toFun x := (localEval K).toLinearMap.comp ((D i x).restrictScalars K)
  map_add' := by intro x y; ext z; simp
  map_smul' := by
    intro r x
    ext y
    change localEval K (D i (r • x) y) = r • localEval K (D i x y)
    rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply, map_smul]

/-- The actual residue form is the residue of the uniquely divided original form. -/
theorem globalResidueForm_apply (i : ℕ) (x y : T i) :
    globalResidueForm H Δ μ i x y = localEval K (D i x y) := rfl

/-- Symmetry of the divided form survives the actual residue evaluation. -/
theorem globalResidueForm_isSymm (i : ℕ) : LinearMap.IsSymm (globalResidueForm H Δ μ i) := by
  constructor
  intro x y
  exact congrArg (localEval K) ((BGG.Jantzen.dividedForm_isSymm B
    ⟨form_symmetric H Δ μ π⟩ π (localParameter_irreducible K).ne_zero i).eq x y)

/-- The canonical map sends an integral lattice lift to its actual global reduced quotient class. -/
def actualLayerProjection (i : ℕ) : T i →ₗ[K] ActualLayer H Δ μ i :=
  (((reducedFiltration H Δ μ (i+1)).comap (reducedFiltration H Δ μ i).subtype).mkQ.restrictScalars K).comp
    ((((localEvaluate H Δ μ).restrictScalars K).comp ((T i).subtype.restrictScalars K)).codRestrict
      ((reducedFiltration H Δ μ i).restrictScalars K) (by
        intro x
        exact Submodule.mem_map.mpr ⟨x,(full_mem_lattice_iff H Δ μ i x).mp x.property,rfl⟩))

/-- Every genuine global layer class has an actual integral lattice lift. -/
theorem actualLayerProjection_surjective (i : ℕ) : Function.Surjective (actualLayerProjection H Δ μ i) := by
  intro z
  obtain ⟨v,rfl⟩ := Submodule.mkQ_surjective
    ((reducedFiltration H Δ μ (i+1)).comap (reducedFiltration H Δ μ i).subtype) z
  obtain ⟨x,hx,hxv⟩ := Submodule.mem_map.mp v.property
  refine ⟨⟨x,(full_mem_lattice_iff H Δ μ i x).mpr hx⟩,?_⟩
  change Submodule.mkQ _ ⟨localEvaluate H Δ μ x,_⟩ = Submodule.mkQ _ v
  congr 1
  exact Subtype.ext hxv

/-- The canonical quotient map vanishes exactly when its actual reduction lies one layer deeper. -/
theorem actualLayerProjection_eq_zero_iff (i : ℕ) (x : T i) :
    actualLayerProjection H Δ μ i x = 0 ↔ localEvaluate H Δ μ x ∈ reducedFiltration H Δ μ (i+1) :=
  Submodule.Quotient.mk_eq_zero _

/-- The exact global radical is the kernel of the canonical projection onto the actual global layer. -/
theorem globalResidueForm_radical (i : ℕ) (x : T i) :
    (∀ y, globalResidueForm H Δ μ i x y = 0) ↔ actualLayerProjection H Δ μ i x = 0 := by
  rw [actualLayerProjection_eq_zero_iff, ← global_radical_lift_iff]
  apply forall_congr'
  intro y
  rw [globalResidueForm_apply, localEval_eq_zero_iff_dvd]
  rw [← BGG.Jantzen.dividedForm_spec B π (localParameter_irreducible K).ne_zero i x y, pow_succ]
  exact (mul_dvd_mul_iff_left (pow_ne_zero i (localParameter_irreducible K).ne_zero)).symm

/-- The full enveloping action preserves the actual integral lattice used as lifts. -/
def latticeAction (i : ℕ) (a : U) (x : T i) : T i :=
  ⟨a • (x : M),(full_mem_lattice_iff H Δ μ i _).mpr (by
    intro y
    rw [form_contravariant]
    exact ((full_mem_lattice_iff H Δ μ i x).mp x.property) _)⟩

/-- Canonical passage to the global layer commutes with every enveloping-algebra element. -/
theorem actualLayerProjection_action (i : ℕ) (a : U) (x : T i) :
    actualLayerProjection H Δ μ i (latticeAction H Δ μ i a x) = a • actualLayerProjection H Δ μ i x := by
  let Q := (reducedFiltration H Δ μ (i+1)).comap (reducedFiltration H Δ μ i).subtype
  change Q.mkQ ⟨localEvaluate H Δ μ (a • (x : M)),_⟩ =
    a • Q.mkQ ⟨localEvaluate H Δ μ x,_⟩
  rw [← map_smul]
  congr 1
  apply Subtype.ext
  exact map_smul (localEvaluate H Δ μ) a (x : M)

/-- Division and residue preserve the full U(g)-contravariance identity on integral lifts. -/
theorem globalResidueForm_action (i : ℕ) (a : U) (x y : T i) :
    globalResidueForm H Δ μ i (latticeAction H Δ μ i a x) y =
      globalResidueForm H Δ μ i x
        (latticeAction H Δ μ i (unop ((Chevalley.rootAntiInvolution H Δ).envelopingHom a)) y) := by
  change localEval K (D i (latticeAction H Δ μ i a x) y) =
    localEval K (D i x (latticeAction H Δ μ i
      (unop ((Chevalley.rootAntiInvolution H Δ).envelopingHom a)) y))
  apply congrArg (localEval K)
  apply mul_left_cancel₀ (pow_ne_zero i (localParameter_irreducible K).ne_zero)
  simp only [globalDividedForm]
  rw [BGG.Jantzen.dividedForm_spec, BGG.Jantzen.dividedForm_spec]
  exact form_contravariant H Δ μ π a x y

/-- Every actual global Jantzen layer carries the descended original form, symmetric, nondegenerate and fully contravariant. -/
theorem exists_actualLayerForm (i : ℕ) :
    ∃ C : LinearMap.BilinForm K (ActualLayer H Δ μ i),
      LinearMap.IsSymm C ∧ C.Nondegenerate ∧ IsContravariant (Chevalley.rootAntiInvolution H Δ) C ∧
      ∀ x y : T i, C (actualLayerProjection H Δ μ i x) (actualLayerProjection H Δ μ i y) =
        localEval K (D i x y) := by
  obtain ⟨C,hs,hn,hc⟩ := BGG.Jantzen.exists_form_of_radical (globalResidueForm H Δ μ i)
    (globalResidueForm_isSymm H Δ μ i) (actualLayerProjection H Δ μ i)
    (actualLayerProjection_surjective H Δ μ i) (globalResidueForm_radical H Δ μ i)
  refine ⟨C,hs,hn,?_,hc⟩
  intro a v w
  obtain ⟨x,rfl⟩ := actualLayerProjection_surjective H Δ μ i v
  obtain ⟨y,rfl⟩ := actualLayerProjection_surjective H Δ μ i w
  rw [← actualLayerProjection_action, ← actualLayerProjection_action, hc, hc]
  exact globalResidueForm_action H Δ μ i a x y

end BGG.Jantzen.Deformation
