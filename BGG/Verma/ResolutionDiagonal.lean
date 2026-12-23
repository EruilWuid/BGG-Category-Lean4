import BGG.Verma.ResolutionEntries

/-! Diagonal vertex scalings on the actual biproducts of Verma modules. -/
set_option Elab.async false
noncomputable section
namespace BGG.Verma.ResolutionMaps
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open WeakBGGCanonicalBiproduct WeakBGGScalarMatrix BGG.Weight
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "len" => RootWords.length (rootSystem H) Δ
local notation "ℓ" => weylLength H Δ
local notation "w₀" => RootWords.longest (rootSystem H) Δ
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
variable (g : (rootSystem H).weylGroup → K) (hg : ∀ x, g x ≠ 0)
local notation "C" => term H Δ lam
local notation "S" => summand H Δ lam


def vertexScalar {n : ℕ} (w : Layer H Δ n) (a : K) : S w ⟶ S w :=
  ObjectProperty.homMk (ModuleCat.ofHom (a •
    (LinearMap.id : Space H Δ (Center.dotAction H Δ w.val.val lam) →ₗ[U]
      Space H Δ (Center.dotAction H Δ w.val.val lam))))

omit [IsAlgClosed K] in
theorem vertexScalar_one {n : ℕ} (w : Layer H Δ n) :
    vertexScalar H Δ lam w 1 = 𝟙 (S w) := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  exact one_smul K (LinearMap.id : Space H Δ (Center.dotAction H Δ w.val.val lam) →ₗ[U]
    Space H Δ (Center.dotAction H Δ w.val.val lam))

omit [IsAlgClosed K] in
theorem vertexScalar_comp {n : ℕ} (w : Layer H Δ n) (a b : K) :
    vertexScalar H Δ lam w a ≫ vertexScalar H Δ lam w b = vertexScalar H Δ lam w (b*a) := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact smul_smul b a (show Space H Δ (Center.dotAction H Δ w.val.val lam) from x)

def vertexIso (hg : ∀ x, g x ≠ 0) {n : ℕ} (w : Layer H Δ n) : S w ≅ S w where
  hom := vertexScalar H Δ lam w (g (w.val*w₀))
  inv := vertexScalar H Δ lam w (g (w.val*w₀))⁻¹
  hom_inv_id := by rw [vertexScalar_comp,inv_mul_cancel₀ (hg _),vertexScalar_one]
  inv_hom_id := by rw [vertexScalar_comp,mul_inv_cancel₀ (hg _),vertexScalar_one]

def diagonal (hg : ∀ x, g x ≠ 0) (n : ℕ) : C n ≅ C n :=
  biproduct.mapIso (vertexIso H Δ lam g hg (n:=n))

theorem diagonal_zero (ht : g w₀ = 1) :
    (diagonal H Δ lam g hg 0).hom = 𝟙 (C 0) := by
  apply biproduct.hom_ext' _ _
  intro w
  have hw : w.val = 1 := (weylLength_eq_zero_iff H Δ w.val).mp
    ((weylLength_eq_rootWords_length H Δ w.val).trans w.property)
  change biproduct.ι (S) w ≫ biproduct.map (fun z : Layer H Δ 0 =>
    vertexScalar H Δ lam z (g (z.val*w₀))) = _
  rw [biproduct.ι_map,hw,one_mul,ht,vertexScalar_one,Category.id_comp]
  exact (Category.comp_id (biproduct.ι (S) w)).symm

variable (D : Differentials H Δ lam)

def rescale (hg : ∀ x, g x ≠ 0) (D : Differentials H Δ lam) : Differentials H Δ lam := fun n =>
  (diagonal H Δ lam g hg (n+1)).inv ≫ D n ≫ (diagonal H Δ lam g hg n).hom

theorem intertwines (n : ℕ) :
    (diagonal H Δ lam g hg (n+1)).hom ≫ rescale H Δ lam g hg D n =
      D n ≫ (diagonal H Δ lam g hg n).hom := by
  rw [rescale,Iso.hom_inv_id_assoc]

theorem part_rescale {n : ℕ} (w : Layer H Δ (n+1)) (v : Layer H Δ n) :
    part H Δ lam (rescale H Δ lam g hg D) w v =
      vertexScalar H Δ lam w (g (w.val*w₀))⁻¹ ≫ part H Δ lam D w v ≫
        vertexScalar H Δ lam v (g (v.val*w₀)) := by
  simp only [part,rescale,diagonal,biproduct.mapIso_hom,biproduct.mapIso_inv,
    Category.assoc,biproduct.ι_map_assoc,biproduct.map_π]
  rfl

end BGG.Verma.ResolutionMaps
