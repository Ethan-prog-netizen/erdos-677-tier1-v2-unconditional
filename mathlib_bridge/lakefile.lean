import Lake
open Lake DSL

package «erdos677_tier1_v2_mathlib_bridge» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.14.0"

require erdos677_tier1_v2 from "../core"

@[default_target]
lean_lib «Erdos677Tier1V2MathlibBridge» where
  roots := #[`Erdos677Tier1V2MathlibBridge]
