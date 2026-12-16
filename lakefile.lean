import Lake
open Lake DSL

package «hilton-milnor» where
  moreLeanArgs := #[]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

require WhiteheadProject from git
  "https://github.com/Cesssna172/WhiteheadProject.git" @
  "6956018e2555c348a7c31dc257458c8c7da555e5"

@[default_target] lean_lib HiltonMilnor
