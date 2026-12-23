import BGG.Verma.BottPositiveCohomology
import BGG.Verma.BottNegativeCochainCartan

/-! The ordinary positive Cartan cochain action and its sign under Chevalley transport. -/

noncomputable section

namespace BGG.Verma.BottPositiveCochainCartan

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular CEFreeCochains

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base) (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)

open scoped ModuleCat.Algebra
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "V" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "X₋" => (Functor.obj (BottNegativeResolution.restrictNegative H Δ)
  (ObjectProperty.FullSubcategory.obj (BottNegativeWeights.endpoint H Δ lam)) : ModuleCat V)
local notation "X₊" => BottPositiveCohomology.positiveModule H Δ lam
local notation "D" => EnvelopingTensorCohomology.Coefficient (K := K) (L := nNeg H Δ) X₋
local notation "θ" => Chevalley.nilradicalEquiv H Δ
local notation "ce" => BottPositiveCohomology.coefficientEquiv H Δ lam hlam
local notation "dualEval" => EnvelopingTensorCohomology.coefficientEquivDual (K := K) (L := nNeg H Δ) X₋
local notation "Co₊" n => ((⋀[K]^n (nPos H Δ)) →ₗ[K] X₊)
local notation "Co₋" n => ((⋀[K]^n (nNeg H Δ)) →ₗ[K] D)
local notation "wedgeMap" n => exteriorPower.map n (LieHom.toLinearMap (LieEquiv.toLieHom (θ)))

set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

/-- The positive nilradical carries the adjoint Cartan operator. -/
def nilradicalOperator (h : H) : Module.End K (nPos H Δ) :=
  LieModule.toEnd K H (generatorBasis H Δ).borelUpper h

/-- Chevalley transport reverses the Cartan action on exterior arguments. -/
theorem exterior_operator (n : ℕ) (h : H) (w : ⋀[K]^n (nPos H Δ)) :
    (wedgeMap n) (ExteriorPowerAction.induced n (nilradicalOperator H Δ h) w) =
      -ExteriorPowerAction.induced n (CENegativeCartan.nilradicalOperator H Δ h) ((wedgeMap n) w) := by
  let σ := LieAntiInvolution.negLieEquiv (Chevalley.rootAntiInvolution H Δ)
  let a := CENegativeCartan.nilradicalOperator H Δ h
  have hcomm : ((θ).toLieHom.toLinearMap).comp (nilradicalOperator H Δ h) =
      (-a).comp (θ).toLieHom.toLinearMap := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change σ ⁅(h : L),(v : L)⁆ = -⁅(h : L),σ (v : L)⁆
    rw [LieEquiv.map_lie, Chevalley.negTranspose_cartan, neg_lie]
  have he := LinearMap.congr_fun (CENegativeCartan.exterior_induced_natural n
    (θ).toLieHom.toLinearMap (nilradicalOperator H Δ h) (-a) hcomm) w
  change (wedgeMap n) (ExteriorPowerAction.induced n (nilradicalOperator H Δ h) w) =
    ExteriorPowerAction.induced n (-a) ((wedgeMap n) w) at he
  have ha : ExteriorPowerAction.induced n (-a) = -ExteriorPowerAction.induced n a := by
    have hn : -a = (-1 : K) • a := by
      apply LinearMap.ext
      intro v
      simp only [LinearMap.neg_apply, LinearMap.smul_apply, neg_one_smul]
    rw [hn, ExteriorPowerAction.induced_smul]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.neg_apply, LinearMap.smul_apply, neg_one_smul]
  rw [ha] at he
  exact he

/-- The usual Cartan cochain action: action on the value minus action on the exterior argument. -/
def operator (n : ℕ) (h : H) : Module.End K (Co₊ n) where
  toFun f := (BottPositiveCohomology.coefficientCartan H Δ lam h).comp f -
    f.comp (ExteriorPowerAction.induced n (nilradicalOperator H Δ h))
  map_add' f g := by
    apply LinearMap.ext
    intro w
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add]
    abel
  map_smul' r f := by
    apply LinearMap.ext
    intro w
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, map_smul, smul_sub]

/-- The ordinary cochain pullback between the two signed-transpose models. -/
def pullback (n : ℕ) : (Co₋ n) ≃ₗ[K] (Co₊ n) :=
  CEFreeCohomologyTransport.cochainLinearEquiv (θ) (ce).symm n

theorem pullback_apply (n : ℕ) (f : Co₋ n) (w : ⋀[K]^n (nPos H Δ)) :
    (ce) (pullback H Δ lam hlam n f w) = f ((wedgeMap n) w) := by
  change (ce) ((ce).symm (f ((wedgeMap n) w))) = _
  exact (ce).apply_symm_apply _

/-- Under the signed-transpose pullback the Cartan cochain operators have opposite signs. -/
theorem operator_pullback (n : ℕ) (h : H) (f : Co₋ n) :
    operator H Δ lam n h (pullback H Δ lam hlam n f) =
      -pullback H Δ lam hlam n (BottNegativeCochainCartan.operator H Δ lam n h f) := by
  letI := (BottNegativeWeights.objectWeights H Δ (BottNegativeWeights.endpoint H Δ lam)).lieRing
  apply LinearMap.ext
  intro w
  apply (ce).injective
  apply (dualEval).injective
  apply LinearMap.ext
  intro x
  let g := pullback H Δ lam hlam n f
  let a := ExteriorPowerAction.induced n (nilradicalOperator H Δ h)
  let wn := (wedgeMap n) w
  let op := BottNegativeCochainCartan.operator H Δ lam n h
  have hc := BottPositiveCohomology.coefficientCartan_eval H Δ lam hlam h (g w) x
  change (dualEval) ((ce) (BottPositiveCohomology.coefficientCartan H Δ lam h (g w))) x =
    (dualEval) ((ce) (g w)) ⁅h,x⁆ at hc
  change (dualEval) ((ce) (BottPositiveCohomology.coefficientCartan H Δ lam h (g w) - g (a w))) x =
    (dualEval) ((ce) (-(pullback H Δ lam hlam n (op f)) w)) x
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply]
  rw [hc, pullback_apply H Δ lam hlam n f w, pullback_apply H Δ lam hlam n f (a w),
    pullback_apply H Δ lam hlam n (op f) w]
  change (dualEval) (f wn) ⁅h,x⁆ - (dualEval) (f ((wedgeMap n) (a w))) x =
    -(dualEval) (op f wn) x
  rw [exterior_operator H Δ n h w, map_neg, map_neg, LinearMap.neg_apply,
    BottNegativeCochainCartan.operator_eval]
  abel

/-- The positive cochain pullback is a chain map for the ordinary differential. -/
theorem differential_pullback (n : ℕ) (f : Co₋ n) :
    differential n (pullback H Δ lam hlam n f) =
      pullback H Δ lam hlam (n+1) (differential n f) :=
  CEFreeCohomologyTransport.differential_cochainMap (θ).toLieHom (ce).symm.toLinearMap
    (BottPositiveCohomology.coefficientEquiv_symm_smul H Δ lam hlam) n f

include hlam in
/-- The ordinary positive cochain operator commutes with the actual positive differential. -/
theorem differential_operator (n : ℕ) (h : H) (f : Co₊ n) :
    differential n (operator H Δ lam n h f) = operator H Δ lam (n+1) h (differential n f) := by
  obtain ⟨g,rfl⟩ := (pullback H Δ lam hlam n).surjective f
  rw [operator_pullback H Δ lam hlam, differential_pullback H Δ lam hlam n g,
    operator_pullback H Δ lam hlam]
  change CEFreeCohomology.coboundary n (-(pullback H Δ lam hlam n
    (BottNegativeCochainCartan.operator H Δ lam n h g))) = _
  rw [map_neg]
  change -differential n (pullback H Δ lam hlam n (BottNegativeCochainCartan.operator H Δ lam n h g)) = _
  rw [differential_pullback H Δ lam hlam, BottNegativeCochainCartan.differential_operator]

end BGG.Verma.BottPositiveCochainCartan
