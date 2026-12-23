import BGG.Verma.ShapovalovElementWall
import BGG.Center.ShapovalovDegree

/-! Universal PBW remainders and the actual root-wall left ideal. -/
noncomputable section
namespace BGG.Verma
open Module TensorProduct LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.PBW
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "UN" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "UB" => UniversalEnvelopingAlgebra K (bNeg H Δ)
local notation "UPB" => UniversalEnvelopingAlgebra K (bPos H Δ)
local notation "UH" => UniversalEnvelopingAlgebra K H
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "P" => MvPolynomial Δ.support K
local notation "W" => OrderedWord (finrank K (nNeg H Δ))

/-- Removing the Cartan part of an upper-Borel element leaves an actual positive relation. -/
theorem upperBorel_sub_cartan_mem_positive (y : UPB) :
    envelopingMap (bPos H Δ).incl y - envelopingMap H.incl (Center.borelCartanEnveloping H Δ y) ∈
      Center.positiveRelationIdeal H Δ := by
  induction y using BGG.enveloping_induction with
  | hscalar c => simp only [AlgHom.commutes,sub_self]; exact Submodule.zero_mem _
  | hlie y =>
    obtain ⟨⟨h,n⟩,rfl⟩ := (BGG.Lie.Triangular.borelEquiv (generatorBasis H Δ)).surjective y
    have hc : Center.borelCartan H Δ (BGG.Lie.Triangular.borelEquiv (generatorBasis H Δ) (h,n)) = h :=
      BGG.Lie.Triangular.cartanProjection_borelEquiv _ _ _
    rw [envelopingMap_iota]
    change UniversalEnvelopingAlgebra.ι K (_ : L) -
      envelopingMap H.incl (envelopingMap (Center.borelCartan H Δ) (UniversalEnvelopingAlgebra.ι K _)) ∈ Center.positiveRelationIdeal H Δ
    rw [envelopingMap_iota,hc,envelopingMap_iota]
    change UniversalEnvelopingAlgebra.ι K (((BGG.Lie.Triangular.borelEquiv (generatorBasis H Δ)) (h,n) : bPos H Δ) : L) - UniversalEnvelopingAlgebra.ι K (h : L) ∈ _
    rw [BGG.Lie.Triangular.borelEquiv_apply,map_add]
    simpa only [add_sub_cancel_left] using Center.positive_iota_mem_relationIdeal H Δ n
  | hmul a b ha hb =>
    rw [map_mul,map_mul,map_mul]
    have he : envelopingMap (bPos H Δ).incl a * envelopingMap (bPos H Δ).incl b -
        envelopingMap H.incl (Center.borelCartanEnveloping H Δ a) *
          envelopingMap H.incl (Center.borelCartanEnveloping H Δ b) =
        envelopingMap (bPos H Δ).incl a *
          (envelopingMap (bPos H Δ).incl b-envelopingMap H.incl (Center.borelCartanEnveloping H Δ b)) +
        (envelopingMap (bPos H Δ).incl a-envelopingMap H.incl (Center.borelCartanEnveloping H Δ a)) *
          envelopingMap H.incl (Center.borelCartanEnveloping H Δ b) := by noncomm_ring
    rw [he]
    exact (Center.positiveRelationIdeal H Δ).add_mem
      ((Center.positiveRelationIdeal H Δ).smul_mem _ hb)
      (Center.positiveRelationIdeal_mul_cartan H Δ _ ha)
  | hadd a b ha hb =>
    simpa only [map_add,add_sub_add_comm] using (Center.positiveRelationIdeal H Δ).add_mem ha hb

/-- Collect all genuine universal Verma coefficients in one finitely supported vector. -/
def universalVermaCoefficients : U →ₗ[K] (W →₀ P) where
  toFun a := Finsupp.ofSupportFinite (fun w => vermaCoefficientPolynomial H Δ w a) (by
    obtain ⟨S,hS⟩ := vermaCoefficientPolynomial_finite_support H Δ a
    apply S.finite_toSet.subset
    intro w hw
    by_contra hn
    exact hw (hS w hn))
  map_add' a b := by apply Finsupp.ext; intro w; exact map_add (vermaCoefficientPolynomial H Δ w) a b
  map_smul' c a := by apply Finsupp.ext; intro w; exact map_smul (vermaCoefficientPolynomial H Δ w) c a

/-- Lift a single coefficient as a negative PBW monomial times a genuine Cartan polynomial. -/
def lowerCoefficientTerm (w : W) : P →ₗ[K] UB :=
  (LinearMap.mulLeft K (envelopingMap (negativeToLowerBorel H Δ)
    (orderedMonomialBasis (negativeRootBasis H Δ) w))).comp
    ((envelopingMap (cartanToLowerBorel H Δ)).toLinearMap.comp
      (Center.cartanPolynomialInverse H Δ).toLinearMap)

/-- The actual universal lower-Borel representative modulo positive relations. -/
def universalLowerBorelLift : U →ₗ[K] UB :=
  (Finsupp.lsum K (lowerCoefficientTerm H Δ)).comp (universalVermaCoefficients H Δ)

/-- The representative is the explicit finite polynomial-family lift. -/
theorem universalLowerBorelLift_sum (a : U) :
    universalLowerBorelLift H Δ a = polynomialFamilyLowerBorel H Δ
      (universalVermaCoefficients H Δ a).support (orderedMonomialBasis (negativeRootBasis H Δ))
      (fun w => vermaCoefficientPolynomial H Δ w a) := by
  simp only [universalLowerBorelLift,LinearMap.comp_apply,Finsupp.lsum_apply,
    Finsupp.sum,polynomialFamilyLowerBorel,lowerCoefficientTerm]
  rfl

/-- On PBW negative/upper-Borel products the representative retains exactly the Cartan factor. -/
theorem universalLowerBorelLift_factor (x : UN) (y : UPB) :
    universalLowerBorelLift H Δ (envelopingMap (nNeg H Δ).incl x * envelopingMap (bPos H Δ).incl y) =
      envelopingMap (negativeToLowerBorel H Δ) x *
        envelopingMap (cartanToLowerBorel H Δ) (Center.borelCartanEnveloping H Δ y) := by
  have hx : x ∈ Submodule.span K (Set.range (orderedMonomialBasis (negativeRootBasis H Δ))) := by
    rw [(orderedMonomialBasis (negativeRootBasis H Δ)).span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    have he : universalVermaCoefficients H Δ
        (envelopingMap (nNeg H Δ).incl (orderedMonomialBasis (negativeRootBasis H Δ) w) *
          envelopingMap (bPos H Δ).incl y) =
      Finsupp.single w (Center.cartanPolynomial H Δ (Center.borelCartanEnveloping H Δ y)) := by
      apply Finsupp.ext
      intro z
      change vermaCoefficientPolynomial H Δ z _ = _
      rw [vermaCoefficientPolynomial_factor]
      simp only [negativeCoefficient,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
      split_ifs <;> simp_all only [one_smul,zero_smul,borelCharacterPolynomial,AlgHom.comp_apply]
    change Finsupp.lsum K (lowerCoefficientTerm H Δ) (universalVermaCoefficients H Δ _) = _
    rw [he,Finsupp.lsum_single]
    change envelopingMap (negativeToLowerBorel H Δ) _ *
      envelopingMap (cartanToLowerBorel H Δ)
        (Center.cartanPolynomialInverse H Δ (Center.cartanPolynomial H Δ _)) = _
    have hinv : Center.cartanPolynomialInverse H Δ (Center.cartanPolynomial H Δ (Center.borelCartanEnveloping H Δ y)) = Center.borelCartanEnveloping H Δ y :=
      (Center.cartanPolynomialEquiv H Δ).symm_apply_apply _
    rw [hinv]
  | zero => simp only [map_zero,zero_mul]
  | add x z _ _ hx hz => simp only [map_add,add_mul,hx,hz]
  | smul c x _ hx => simp only [map_smul,smul_mul_assoc,hx]

/-- The full universal difference lies in the actual left ideal generated by positive roots. -/
theorem sub_universalLowerBorelLift_mem_positive (a : U) :
    a-envelopingMap (bNeg H Δ).incl (universalLowerBorelLift H Δ a) ∈ Center.positiveRelationIdeal H Δ := by
  obtain ⟨t,rfl⟩ := (BGG.Enveloping.negativeBorelPBWEquiv H Δ).surjective a
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero,sub_zero]; exact Submodule.zero_mem _
  | tmul x y =>
    rw [BGG.Enveloping.negativeBorelPBWEquiv_tmul,universalLowerBorelLift_factor,map_mul,
      enveloping_negativeToLowerBorel,enveloping_cartanToLowerBorel,← mul_sub]
    exact (Center.positiveRelationIdeal H Δ).smul_mem _ (upperBorel_sub_cartan_mem_positive H Δ y)
  | add s t hs ht =>
    simpa only [map_add,add_sub_add_comm] using (Center.positiveRelationIdeal H Δ).add_mem hs ht

/-- The affine coroot element occurring in the original root-wall relation. -/
def rootWallGenerator (a : H.root) (r : ℕ) : U :=
  UniversalEnvelopingAlgebra.ι K (((rootSystem H).coroot a : H) : L) +
    algebraMap K U (Center.rho H Δ ((rootSystem H).coroot a) - (r : K))

/-- The book's full left ideal: the affine coroot relation and all positive generators. -/
def rootWallIdeal (a : H.root) (r : ℕ) : Submodule U U :=
  Submodule.span U {rootWallGenerator H Δ a r} ⊔ Center.positiveRelationIdeal H Δ

/-- Vanishing on every Verma generator on a root wall detects the actual left ideal. -/
theorem mem_rootWallIdeal_of_vanish (a : U) (γ : H.root) (r : ℕ)
    (ha : ∀ lam : H →ₗ[K] K,
      (lam + Center.rho H Δ) ((rootSystem H).coroot γ) = (r : K) →
      a • generator H Δ lam = 0) : a ∈ rootWallIdeal H Δ γ r := by
  have hd (w : W) : Center.rootWallPolynomial H Δ γ r ∣ vermaCoefficientPolynomial H Δ w a := by
    apply rootWallPolynomial_dvd_of_vanish H Δ _ γ r
    intro lam hw
    have hcoord : Center.weightCoordinates H Δ lam = (fun i => lam ((generatorBasis H Δ).h' i)) := by
      funext i
      exact congrArg lam (Center.cartanBasis_apply H Δ i)
    rw [hcoord,vermaCoefficientPolynomial_specialize,ha lam hw,map_zero,map_zero]
  obtain ⟨theta,htheta⟩ := polynomialFamilyLowerBorel_right_factor H Δ
    (universalVermaCoefficients H Δ a).support (orderedMonomialBasis (negativeRootBasis H Δ))
    (fun w => vermaCoefficientPolynomial H Δ w a) (Center.rootWallPolynomial H Δ γ r)
    (fun w _ => hd w)
  have hl : envelopingMap (bNeg H Δ).incl (universalLowerBorelLift H Δ a) ∈
      Submodule.span U {rootWallGenerator H Δ γ r} := by
    rw [universalLowerBorelLift_sum,htheta,map_mul,lowerBorel_rootWall_generator,
      map_add,envelopingMap_iota,AlgHom.commutes]
    change envelopingMap (bNeg H Δ).incl theta * rootWallGenerator H Δ γ r ∈ _
    exact (Submodule.span U {rootWallGenerator H Δ γ r}).smul_mem _
      (Submodule.subset_span (Set.mem_singleton _))
  have h1 : a-envelopingMap (bNeg H Δ).incl (universalLowerBorelLift H Δ a) ∈ rootWallIdeal H Δ γ r :=
    Submodule.mem_sup_right (sub_universalLowerBorelLift_mem_positive H Δ a)
  have h2 : envelopingMap (bNeg H Δ).incl (universalLowerBorelLift H Δ a) ∈ rootWallIdeal H Δ γ r :=
    Submodule.mem_sup_left hl
  simpa only [sub_add_cancel] using (rootWallIdeal H Δ γ r).add_mem h1 h2

end BGG.Verma
