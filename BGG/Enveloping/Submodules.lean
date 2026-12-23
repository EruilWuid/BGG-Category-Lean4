import BGG.Enveloping.Restriction
import Mathlib.Algebra.Lie.Submodule

namespace BGG
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k g M : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
  [AddCommGroup M] [Module k M] [Module (UniversalEnvelopingAlgebra k g) M]
  [IsScalarTower k (UniversalEnvelopingAlgebra k g) M]
  [SMulCommClass (UniversalEnvelopingAlgebra k g) k M]

/-- Restriction of scalars from an enveloping algebra to its Lie algebra.
Kept as an explicit instance to avoid competing with an existing Lie action. -/
@[instance_reducible] def lieRingModuleOfEnveloping : LieRingModule g M :=
  LieRingModule.compLieHom M (restrictEnveloping (k := k) (g := g) (M := M))

@[instance_reducible] def lieModuleOfEnveloping :
    letI := lieRingModuleOfEnveloping (k := k) (g := g) (M := M)
    LieModule k g M :=
  LieModule.compLieHom M (restrictEnveloping (k := k) (g := g) (M := M))

@[simp] theorem lie_of_enveloping (x : g) (v : M) :
    letI := lieRingModuleOfEnveloping (k := k) (g := g) (M := M)
    ⁅x, v⁆ = UniversalEnvelopingAlgebra.ι k x • v := rfl

/-- Every U(g)-submodule is a Lie submodule for the restricted action. -/
def envelopingSubmoduleToLie (N : Submodule (UniversalEnvelopingAlgebra k g) M) :
    letI := lieRingModuleOfEnveloping (k := k) (g := g) (M := M)
    LieSubmodule k g M := by
  letI := lieRingModuleOfEnveloping (k := k) (g := g) (M := M)
  exact { N.restrictScalars k with
    lie_mem := fun {x v} hv => N.smul_mem (UniversalEnvelopingAlgebra.ι k x) hv }

/-- Lie stability implies stability under the whole enveloping algebra. -/
def lieSubmoduleToEnveloping :
    letI := lieRingModuleOfEnveloping (k := k) (g := g) (M := M)
    LieSubmodule k g M → Submodule (UniversalEnvelopingAlgebra k g) M := by
  letI := lieRingModuleOfEnveloping (k := k) (g := g) (M := M)
  intro N
  exact { N.toSubmodule.toAddSubmonoid with
    smul_mem' := fun a v hv =>
      enveloping_smul_mem N.toSubmodule (fun x w hw => N.lie_mem hw) a v hv }

/-- The submodule lattices coincide; this uses generation of U(g), not PBW. -/
def envelopingLieSubmoduleEquiv :
    letI := lieRingModuleOfEnveloping (k := k) (g := g) (M := M)
    Submodule (UniversalEnvelopingAlgebra k g) M ≃o LieSubmodule k g M := by
  letI := lieRingModuleOfEnveloping (k := k) (g := g) (M := M)
  exact {
    toFun := envelopingSubmoduleToLie
    invFun := lieSubmoduleToEnveloping
    left_inv := fun N => by ext v; rfl
    right_inv := fun N => by ext v; rfl
    map_rel_iff' := Iff.rfl }

end BGG
