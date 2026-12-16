import Lake
open Lake DSL

package «hilton-milnor» where
  moreLeanArgs := #[]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "611130ad06ebe04d7560638626983a5a8a1f5511"

@[default_target] lean_lib HiltonMilnor

