import Lake
open Lake DSL

require VersoBlueprint from git "https://github.com/leanprover/verso-blueprint"@"4943d3335ffa9221a39949e60836a8ad5dc2a456"

package BGGBlueprint where
  leanOptions := #[⟨`experimental.module, true⟩]

lean_lib BGGBlueprint where
  roots := #[`BGGBlueprint.Blueprint]
