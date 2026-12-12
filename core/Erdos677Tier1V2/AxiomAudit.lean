import Erdos677Tier1V2

/-!
# Axiom Audit — Erdős Problem #677 Unified Tier 1 v2

Verifies that every unified Tier 1 v1 and v2 theorem depends solely on Lean 4's
standard core axioms (`propext`, `Quot.sound`, `Classical.choice`) with zero
`sorryAx`, zero custom `axiom`, and zero `Lean.ofReduceBool`/`Lean.trustCompiler`.
-/

-- Tier 1 v1 headline theorems (19 audited here; note `k3_reduction` is conditional on `K3CurveHypothesis`)
#print axioms Erdos677.dvd_L_of_Ioc
#print axioms Erdos677.L_dvd_of_forall_Ioc
#print axioms Erdos677.L_dvd_iff
#print axioms Erdos677Tier1.erdos_677_k1
#print axioms Erdos677Tier1.erdos_677_k2
#print axioms Erdos677Tier1.erdos_677_k4_strong
#print axioms Erdos677Tier1.erdos_677_k4
#print axioms Erdos677Tier1.k3_reduction
#print axioms Erdos677Tier1.erdos_677_adjacent_all_k
#print axioms Erdos677Tier1.hanson_lcm0_lt_three_pow
#print axioms Erdos677Tier1.erdos_677_ratio_bound_three
#print axioms Erdos677Tier1.erdos_677_of_m_ge_three_n_plus_two_k
#print axioms Erdos677Tier1.erdos_677_of_m_le_two_k
#print axioms Erdos677Tier1.erdos_677_of_n_eq_zero
#print axioms Erdos677Tier1.erdos_677_of_large_shift
#print axioms Erdos677Tier1.erdos_677_linear_shift_C2
#print axioms Erdos677Tier1.erdos_677_linear_shift_C3
#print axioms Erdos677Tier1.erdos_677_linear_shift_C4
#print axioms Erdos677Tier1.erdos_677_linear_shift_explicit

-- Tier 1 v2 canonical unification bridges & headline theorems (22 theorems)
#print axioms Erdos677Tier1V2.crtLcmBlock_eq_L
#print axioms Erdos677Tier1V2.nearlyCrtLcmBlock_eq_L
#print axioms Erdos677Tier1V2.valSpecBlockLcm_eq_L
#print axioms Erdos677Tier1V2.smallGapLcmRange_eq_L
#print axioms Erdos677Tier1V2.minimalSmoothLk_eq_L
#print axioms Erdos677Tier1V2.erdos_677_of_sharpModulus_dvd_diff
#print axioms Erdos677Tier1V2.erdos_677_of_L0_pred_dvd_diff
#print axioms Erdos677Tier1V2.erdos_677_of_L0_dvd_diff
#print axioms Erdos677Tier1V2.erdos_677_k3_even_diff
#print axioms Erdos677Tier1V2.erdos_677_k6_twenty_dvd_diff
#print axioms Erdos677Tier1V2.nair_L0_ge_two_pow
#print axioms Erdos677Tier1V2.erdos_677_nearly_crt_poly_corridor
#print axioms Erdos677Tier1V2.erdos_677_single_prime_corridor_cubic
#print axioms Erdos677Tier1V2.prime_power_shift_no_fixed_point
#print axioms Erdos677Tier1V2.erdos_677_of_m_le_gcd_D_L0
#print axioms Erdos677Tier1V2.lcm_dvd_shift_window
#print axioms Erdos677Tier1V2.shift_window_power_bound
#print axioms Erdos677Tier1V2.minimal_smooth_ratio_bound
#print axioms Erdos677Tier1V2.minimal_smooth_shift_floor
#print axioms Erdos677Tier1V2.erdos_677_k3_minimal_smooth
#print axioms Erdos677Tier1V2.not_bilu_tichy_standard_pair_all_k_ge_3
#print axioms Erdos677Tier1V2.erdos677_fixed_k_finiteness_bridge
