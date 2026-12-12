Shim used to type-check the adapter on Mathlib v4.14.0: place `Finset_shim.lean` at
`FormalConjecturesForMathlib/Algebra/GCDMonoid/Finset.lean` in a copy of `mathlib_bridge/`, add libs
`FormalConjecturesForMathlib` and `Erdos677Tier1V2FCAdapter` to its lakefile, then `lake build Erdos677Tier1V2FCAdapter`.
Result: 5 adapter theorems, axioms ⊆ {propext, Classical.choice, Quot.sound}.
