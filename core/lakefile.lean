import Lake
open Lake DSL

package «erdos677_tier1_v2» where

lean_lib «Erdos677» where
  roots := #[`Erdos677]

lean_lib «Erdos677K3K4» where
  roots := #[`Erdos677K3K4.Jacobi, `Erdos677K3K4.K4Pell, `Erdos677K3K4.K4, `Erdos677K3K4.K3]

lean_lib «Erdos677LowerBeta» where
  roots := #[`Erdos677LowerBeta]

lean_lib «Erdos677Tier1» where
  roots := #[`Erdos677Tier1]

@[default_target]
lean_lib «Erdos677Tier1V2» where
  roots := #[`Erdos677Tier1V2]
