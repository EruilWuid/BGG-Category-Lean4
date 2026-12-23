import BGG.Verma.BottNegativeResolution
import BGG.Verma.VermaNegativeHomTrivial
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace BGG.Verma.BottNegativeHom
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open WeakBGGCanonicalBiproduct
open scoped BigOperators Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts CEAugmentation.freeTrivialModule
  NegativeHomTrivial.negativeModule NegativeHomTrivial.trivialComm
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
local notation "N" => UniversalEnvelopingAlgebra K (nNeg H Δ)
local notation "F" => BottNegativeResolution.forgetToNegative H Δ
local notation "J" => summand H Δ lam

local instance additive : (BottNegativeResolution.forgetToNegative H Δ).Additive := { map_add := rfl }

def incl {n : ℕ} (w : Layer H Δ n) := (BottNegativeResolution.forgetToNegative H Δ).map (biproduct.ι (summand H Δ lam) w)
def proj {n : ℕ} (w : Layer H Δ n) := (BottNegativeResolution.forgetToNegative H Δ).map (biproduct.π (summand H Δ lam) w)

theorem decompose (n : ℕ) (x : BottNegativeResolution.term H Δ lam n) :
    letI := Fintype.ofFinite (Layer H Δ n)
    ∑ w : Layer H Δ n, incl H Δ lam w (proj H Δ lam w x) = x := by
  letI := Fintype.ofFinite (Layer H Δ n)
  let G := BottNegativeResolution.forgetToNegative H Δ
  letI := BottNegativeResolution.preserves_layer H Δ lam n
  have hb := isBilimitOfPreserves G (biproduct.isBilimit (summand H Δ lam (n := n)))
  have h := IsBilimit.total hb
  change ∑ w : Layer H Δ n, proj H Δ lam w ≫ incl H Δ lam w = 𝟙 _ at h
  have hh := congrArg ModuleCat.Hom.hom h
  simp only [ModuleCat.hom_sum,ModuleCat.hom_comp,ModuleCat.hom_id] at hh
  have he : (∑ w : Layer H Δ n, (incl H Δ lam w).hom.comp (proj H Δ lam w).hom) x = x :=
    DFunLike.congr_fun hh x
  exact (LinearMap.sum_apply Finset.univ
    (fun w : Layer H Δ n => (incl H Δ lam w).hom.comp (proj H Δ lam w).hom) x).symm.trans he

theorem map_decompose {V : Type u} [AddCommGroup V] [Module N V] (n : ℕ)
    (f : BottNegativeResolution.term H Δ lam n →ₗ[N] V) (x : BottNegativeResolution.term H Δ lam n) :
    letI := Fintype.ofFinite (Layer H Δ n)
    f x = ∑ w : Layer H Δ n, f (incl H Δ lam w (proj H Δ lam w x)) := by
  letI := Fintype.ofFinite (Layer H Δ n)
  let a (w : Layer H Δ n) : BottNegativeResolution.term H Δ lam n := incl H Δ lam w (proj H Δ lam w x)
  exact (congrArg f (decompose H Δ lam n x).symm).trans (map_sum f a Finset.univ)

abbrev Cochains (n : ℕ) := BottNegativeResolution.term H Δ lam n →ₗ[N] K

def homDifferential (n : ℕ) : Cochains H Δ lam n →ₗ[K] Cochains H Δ lam (n+1) where
  toFun f := f.comp (BottNegativeResolution.differential H Δ lam hlam n).hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem homDifferential_zero (n : ℕ) : homDifferential H Δ lam hlam n = 0 := by
  letI (k : ℕ) := Fintype.ofFinite (Layer H Δ k)
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro x
  let d := (BottNegativeResolution.differential H Δ lam hlam n).hom
  change f (d x) = 0
  change (f.comp d) x = 0; rw [map_decompose H Δ lam (n+1) (f.comp d) x]
  apply Finset.sum_eq_zero
  intro w _
  let z := proj H Δ lam w x
  change f (d (incl H Δ lam w z)) = 0
  rw [map_decompose H Δ lam n f (d (incl H Δ lam w z))]
  apply Finset.sum_eq_zero
  intro v _
  have hne : Center.dotAction H Δ w.val.val lam ≠ Center.dotAction H Δ v.val.val lam := by
    intro h
    have h' := Weight.dominant_weylDot_injective H Δ hlam h
    have := congrArg (RootWords.length (rootSystem H) Δ) h'
    rw [w.property,v.property] at this
    omega
  exact NegativeHomTrivial.precomposition_zero H Δ hne
    (component H Δ lam hlam w v).hom.hom (f.comp (incl H Δ lam v).hom) z

def coordinates (n : ℕ) : Cochains H Δ lam n ≃ₗ[K] (Layer H Δ n → K) := by
  letI := Fintype.ofFinite (Layer H Δ n)
  let ev : Cochains H Δ lam n →ₗ[K] (Layer H Δ n → K) :=
    { toFun := fun f w => f (incl H Δ lam w (generator H Δ (Center.dotAction H Δ w.val.val lam)))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply LinearEquiv.ofBijective ev
  constructor
  · intro f g h
    ext x
    rw [map_decompose H Δ lam n f x,map_decompose H Δ lam n g x]
    apply Finset.sum_congr rfl
    intro w _
    have hc := congrFun h w
    have he := (NegativeHomTrivial.evaluationEquiv H Δ (Center.dotAction H Δ w.val.val lam)).injective
      (show NegativeHomTrivial.evaluationEquiv H Δ _ (f.comp (incl H Δ lam w).hom) =
        NegativeHomTrivial.evaluationEquiv H Δ _ (g.comp (incl H Δ lam w).hom) from hc)
    exact DFunLike.congr_fun he _
  · intro c
    let j (w : Layer H Δ n) : (BottNegativeResolution.forgetToNegative H Δ).obj (J w) ⟶ ModuleCat.of N K :=
      ConcreteCategory.ofHom (C := ModuleCat N)
        ((NegativeHomTrivial.evaluationEquiv H Δ (Center.dotAction H Δ w.val.val lam)).symm (c w))
    let G := BottNegativeResolution.forgetToNegative H Δ
    letI := BottNegativeResolution.preserves_layer H Δ lam n
    let hb := isBilimitOfPreserves G (biproduct.isBilimit (summand H Δ lam (n := n)))
    let cone := Cofan.mk (ModuleCat.of N K) j
    let z := hb.isColimit.desc cone
    refine ⟨z.hom,?_⟩
    funext w
    have hh : incl H Δ lam w ≫ z = j w := hb.isColimit.fac cone ⟨w⟩
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hh) _).trans
      ((NegativeHomTrivial.evaluationEquiv H Δ (Center.dotAction H Δ w.val.val lam)).apply_symm_apply (c w))

theorem hom_finrank (n : ℕ) : finrank K (Cochains H Δ lam n) = Nat.card (Layer H Δ n) := by
  letI := Fintype.ofFinite (Layer H Δ n)
  rw [(coordinates H Δ lam n).finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end BGG.Verma.BottNegativeHom
