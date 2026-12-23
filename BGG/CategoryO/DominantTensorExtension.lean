import BGG.CategoryO.VermaExtensionIntoTensor
import BGG.CategoryO.DominantVermaEnvelope
import BGG.CategoryO.TranslationRootCosetFlag
import BGG.CategoryO.FiniteTensorInjective

/-! Extending maps to a tensor product with a dominant Verma by embedding
it into the corresponding tensor product with the largest projective. -/
set_option Elab.async false
noncomputable section
namespace BGG.SocleCount
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO ProjectiveClassification Weight
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "Wt" => H →ₗ[K] K
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "ρ" => Center.rho H Δ
local notation "w₀" => RootWords.longest (rootSystem H) Δ
local notation "dot" => Center.dotAction H Δ
local notation "V" => vermaObject H Δ
local notation "S" => NativeVermaExtensions.simpleObj H Δ
local notation "P₀" => P H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000


open TranslationFunctors
open scoped TensorProduct

theorem longest_injective (a : Wt) (ha : DominantIntegral H Δ a) : Injective (P₀ (dot (w₀).val a)) := by
  let w : Center.simpleReflectionGroup H Δ := ⟨(w₀).val,by
    rw [Center.simpleReflectionGroup_eq_weylGroup]; exact (w₀).property⟩
  have hint := CategoryO.integralWeight_dotAction H Δ w a (Center.integralWeight_of_dominantIntegral H Δ ha)
  have hshift : DominantIntegral H Δ (a+ρ) := by
    intro j
    obtain ⟨n,hn⟩ := ha j
    exact ⟨n+1,by rw [LinearMap.add_apply,Center.rho_coroot,hn,Nat.cast_succ]⟩
  have hd := Verma.ShiftedDominantEmbeddings.longest_antidominant H Δ a hshift
  let ν := -(dot (w₀).val a) - ρ
  have hν : DominantIntegral H Δ ν := Verma.antidominant_tensor_weight_dominant H Δ (dot (w₀).val a) hint hd
  have he : -ρ - ν = dot (w₀).val a := by dsimp [ν]; abel
  have hI := AntidominantTensorInjective.cover_injective H Δ ν hν
  rw [he] at hI
  exact hI

variable (E : Type u) [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E] [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]
  [Module.Finite K E]
local notation "T" => tensorFunctor H Δ E

theorem tensor_extend {X Y I Z : CategoryO.{u,u,u} K L H (nPos H Δ)}
    (d : Wt) (i : X ⟶ V d) [Mono i] (hi : i ≠ 0) [Injective I]
    (j : Y ⟶ I) (q : I ⟶ Z) (hj : Function.Injective j.hom.hom)
    (he : Function.Exact j.hom.hom q.hom.hom)
    (F : VermaFiltration (M:=Z.obj) H Δ) :
    Function.Surjective (restrict H Δ d i ((T).obj Y)) := by
  let := FiniteTensorInjective.tensor_injective H Δ E I inferInstance
  obtain ⟨G⟩ : Nonempty (VermaFiltration (M:=((T).obj Z).obj) H Δ) :=
    TranslationRootCosetFlag.tensor_flag H Δ E F
  exact extend_in_kernel H Δ d i hi ((T).map j) ((T).map q)
    (Module.Flat.lTensor_preserves_injective_linearMap (M:=E) (j.hom.hom.restrictScalars K) hj)
    (tensorEnvelopingMap_exact_left (E:=E) j.hom.hom q.hom.hom he) G

theorem dominant_tensor_extend {X : CategoryO.{u,u,u} K L H (nPos H Δ)}
    (d : Wt) (i : X ⟶ V d) [Mono i] (hi : i ≠ 0)
    (a : Wt) (ha : DominantIntegral H Δ a) :
    Function.Surjective (restrict H Δ d i ((T).obj (V a))) := by
  obtain ⟨f,hf,⟨F⟩⟩ := exists_dominantVerma_embedding_antidominantProjective H Δ a ha
  let I := P₀ (dot (w₀).val a)
  let Z : CategoryO.{u,u,u} K L H (nPos H Δ) :=
    ⟨ModuleCat.of U (I.obj ⧸ f.range), I.property.quotient f.range⟩
  let j : V a ⟶ I := ObjectProperty.homMk (ModuleCat.ofHom f)
  let q : I ⟶ Z := ObjectProperty.homMk (ModuleCat.ofHom f.range.mkQ)
  let : Injective I := longest_injective H Δ a ha
  refine tensor_extend H Δ E d i hi j q hf ?_ F
  intro x
  exact Submodule.Quotient.mk_eq_zero _

end BGG.SocleCount
