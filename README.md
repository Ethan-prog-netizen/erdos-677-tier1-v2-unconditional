# Erdős Problem #677 — Tier 1 v2 Unconditional Lean 4.14.0 & Mathlib Bridge Pack

**Target problem (`FormalConjectures/ErdosProblems/677.lean`):**
$$\forall (m, n, k : \mathbb{N}),\; k > 0 \to m \ge n + k \to \operatorname{lcm}(m+1,\dots,m+k) \neq \operatorname{lcm}(n+1,\dots,n+k).$$

**Honest Scope Statement:** This repository contains **verified partial progress** toward Erdős Problem #677. It is **NOT** a proof of the full open conjecture.

## Summary of Unconditional Theorems (`core/` + `mathlib_bridge/`)

All theorems below are formally verified in **pure `Init`-only Lean 4.14.0** (zero `sorry`, zero custom `axiom`, zero `native_decide`) onto the single canonical definition `Erdos677.L k n` and bridged in `mathlib_bridge/Erdos677Tier1V2MathlibBridge.lean` to the exact `Finset.lcmInterval` definition (`(Finset.Ioc n (n + k)).lcm id`) from `google-deepmind/formal-conjectures`:

1. **Exact Small-$k$ Closures:** Unconditional proofs for $k = 1$, $k = 2$, and $k = 4$ (including the stronger $m \ge n + 2$ bound via quadratic reciprocity, Jacobi symbols, and Pell descent).
2. **Adjacent Blocks & Linear/Large Shifts:** Unconditional closure of all adjacent blocks $m = n + k$ for every $k \ge 1$, large shifts $m + k > k(n + k)$, and explicit linear shifts $m - n \le C k$ ($C = 2, 3, 4$, and general $C \ge 1$).
3. **Hanson, Nair & Lower-Range Bounds:** Unconditional proofs of Hanson's upper bound $\operatorname{lcm}(1,\dots,n) < 3^n$, Nair's lower bound $2^{n-1} \le \operatorname{lcm}(1,\dots,n)$, the global ratio ceiling $m + k < 3(n + k)$, and exclusions for $m \le 2k$ and $n = 0$.
4. **All-$k$ CRT-Adversary Elimination (`CRTAdversary`):** Unconditional book proof that $M_k^* \mid (m - n) \implies L_k(m) \neq L_k(n)$ for **all** $k \ge 1$ and $m > n \ge 0$, where $M_k^* := \operatorname{lcm}\{q < k : q \text{ prime power},\, q \nmid k\}$ — with immediate corollaries for $L_{k-1}(0) \mid D$, $L_k(0) \mid D$, $k = 3$ even shifts ($2 \mid D$), and $k = 6$ ($20 \mid D$).
5. **Nearly-CRT Shifts & Prime-Power Shifts (`NearlyCRTAndPrimePower`):** Universal valuation-spectrum theorem, unconditional elimination of nearly-CRT polynomial corridors ($M_k^* \mid Q \cdot D$ and single-prime-deficient $M_k^*/p \mid D$ with $n + k \le k^3$ for $k \ge 26$), and prime-power shift invariants ($D = q^a$).
6. **Valuation Spectrum & Shift-Window Divisibility (`ValuationSpectrum`, `SmallRelativeGap`):** Exact divisibility $L_k(m) \mid L_{2k-1}(m - n - k)$ and the power bound $(2k-1)!\,m^k < L_{2k-1}(0)(k-1)!\,(m-n)^{2k-1}$.
7. **Minimal-Smooth-LCM Family (`MinimalSmoothLCM`):** Whenever $L_k(m)_{\le k} = L_k(0)$, unconditional ratio ceiling $(m+k)^k k \le (n+k)^k L_k(0)$, zero-loss shift floor $(m+1)^k < (m-n)^{2k-1}$, and exact $k = 3$ closure on this subfamily (`erdos_677_k3_minimal_smooth`).
8. **All-$k \ge 3$ Bilu–Tichy Non-Standard-Pair Obstruction (`BiluTichyFiniteness`):** Unconditional algebraic proof (`not_bilu_tichy_standard_pair_all_k_ge_3`) that $(B P_k(x), A P_k(y))$ is never a Bilu–Tichy standard pair over $\mathbb{Q}$ for any $k \ge 3$ and $A > B \ge 1$.

## Explicitly Conditional Theorems (Clearly Isolated in `core/`, Excluded from Unconditional Claims)

- **General $k = 3$ (`Erdos677Tier1.k3_reduction`):** Conditional on the explicit hypothesis `Erdos677K3K4.K3CurveHypothesis` (integral points on the rank-$\ge 1$ elliptic curve). Unconditional $k = 3$ results in this repo are the $p$-adic reduction, the Weierstrass map, even-shift elimination (`erdos_677_k3_even_diff`), and the minimal-smooth-LCM closure (`erdos_677_k3_minimal_smooth`).
- **Fixed-$k$ Finiteness Bridge (`Erdos677Tier1V2.erdos677_fixed_k_finiteness_bridge`):** Cleanly takes Bilu–Tichy (2000, Theorem 1.1) and the bounded-ratio reduction as explicit theorem hypotheses; the algebraic elimination of all 5 standard pair families (`not_bilu_tichy_standard_pair_all_k_ge_3`) is 100% unconditional.


## Prior work & attribution (please read)

- **Lengths k = 3 and k = 4 were proved in print by Payam Danesh and Raoul Bianchetti** (*IJMTT* 72(9), September 2026), who also reduced k = 5 and 6 to genus-2 quotient curves. The k = 4 closure formalized here (`erdos_677_k4`, `erdos_677_k4_strong`) is a Lean formalization of a result already in the literature, **not a new result**, and nothing in this pack claims priority over Danesh–Bianchetti for k = 3 or k = 4. This pack does **not** close general k = 3 (see below). Attribution as recorded on erdosproblemaday.com/day/677-lcm-bridge (1 Dec 2026 correction).
- Adjacent blocks m = n + k use Sylvester–Schur / Bertrand-type arguments (Erdős 1932/1934, Nagura), formalized from scratch here.
- Hanson (lcm(1..n) < 3^n) and Nair (lcm(1..n) >= 2^(n-1)) are classical.
- Other public k = 5 / k = 6 claims exist (MaxwellLaw/erdos-677-research; k4its1t/erdos-677-length-five; T. Julsgaard preprint). They are **not** used or verified here.

## Built inside a live formal-conjectures checkout (`formal_conjectures_port/`)

A subset (k = 1, 2, adjacent blocks, large shift, linear shift C = 2) is ported to Lean/Mathlib v4.33.1 and **compiles inside `google-deepmind/formal-conjectures`**, using its own `Finset.lcmInterval`. See `formal_conjectures_port/README.md`. The k = 4 and V2-only modules are not ported.

## Direct FormalConjectures adapter, v4.14.0 shim (`formal_conjectures_adapter/`)

`Erdos677Tier1V2FCAdapter.lean` imports `FormalConjecturesForMathlib.Algebra.GCDMonoid.Finset` and states the results with the imported `Finset.lcmInterval` (no local redefinition). It is meant to be dropped into a formal-conjectures checkout. It was type-checked only against Mathlib v4.14.0 with a ℕ-specialized shim of `Finset.lcmInterval` (see `formal_conjectures_adapter/fc_shim_check/`), not against the live formal-conjectures repository (which uses a newer toolchain).

## Verification

```bash
# 1. Pure Init-only Lean 4.14.0 core build + 41-theorem axiom audit
cd core
lake clean && lake build
lake env lean Erdos677Tier1V2/AxiomAudit.lean
python3 scripts/audit_tier1_v2.py

# 2. Mathlib v4.14.0 / FormalConjectures bridge build
cd ../mathlib_bridge
lake update && lake exe cache get && lake build
```

## Independent audit log (Lean 4.14.0 / Mathlib v4.14.0)
- Core: `lake clean && lake build` exit 0, 0 warnings; `scripts/audit_tier1_v2.py` PASS (22 files, 0 forbidden tokens, 41 theorems within `propext/Quot.sound/Classical.choice`).
- Bridge: builds against Mathlib v4.14.0, 0 errors; all 30 `_fc` theorems use only the standard three axioms.
- FC adapter: 5 theorems type-check against a ℕ-specialized shim (not the live formal-conjectures repo).
- Several `_fc` theorems carry explicit side hypotheses (e.g. `sharpModulus k ∣ m - n`, nearly-CRT corridor conditions, `MinimalSmoothLCM`); each is a restricted case.
