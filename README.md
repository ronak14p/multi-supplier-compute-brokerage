# Multi-Supplier GPU Compute Brokerage: SLA Risk-Sharing, Supplier Hold-Up, and Dynamic Margin-Floor Equilibria

**Author:** Ronak Patel (Avon Labs)  
**Date:** December 17, 2026  
**Toolchain:** Lean 4 (`v4.33.1`) + Mathlib (`v4.33.1`), Python 3 (`fractions.Fraction`), Tectonic LaTeX

## Overview

This repository contains the complete Lean 4.33.1 formalization, independent exact rational verification suite, and LaTeX manuscript for *Multi-Supplier GPU Compute Brokerage: SLA Risk-Sharing, Supplier Hold-Up, and Dynamic Margin-Floor Equilibria*.

The formalization analyzes an asset-light GPU compute broker procuring wholesale execution capacity across heterogeneous external GPU suppliers and selling reliability-backed Service-Level Agreement (SLA) commitments to downstream enterprise clients. Across five Lean modules (`64` theorems and `2` supporting lemmas = `66` declarations, zero `sorry`s, zero non-standard axioms), the library establishes:

1. **`ComputeBrokerageSla/MeritOrderRouting.lean` (13 theorems, 1 lemma):** Aggregate capacity necessity, $N$-supplier effective-cost merit-order LP shadow-price optimality and off-margin uniqueness, outage-adjusted merit-order reversal thresholds, worst-case box-shock profit attainment, dynamic margin-floor feasibility, an exact phase transition separating fixed-overhead scale dilution from tier-2 spillover congestion, concentration caps, and uniform margin-floor pricing across demand bands.
2. **`ComputeBrokerageSla/SlaRiskSharing.lean` (13 theorems):** Warm-standby multi-homing failover versus downstream SLA credit refunds, exact parameter frontiers separating self-insurable, failover-rescued, and uninsurable SLAs, $k$-layer backup exponential tail-risk compression, upstream SLA penalty pass-through remediation gains, and optimal limited-liability procurement under imperfect breach-detection telemetry (showing that under positive effort cost $c_e > 0$, detection sensitivity strictly compresses agency rent while false-positive noise strictly and nonlinearly inflates it when detection sensitivity is imperfect).
3. **`ComputeBrokerageSla/SupplierBargaining.lean` (12 theorems):** Piecewise multi-supplier fallback outside-option payoffs, sequential take-it-or-leave-it best-response offers under responder acceptance at indifference and non-negative gains from trade (whose ex-ante expected wholesale price under the accepted optimal offers covers the zero-surplus singleton-IR boundary and coincides on the positive-surplus domain with the deterministic asymmetric Nash bargaining price for all $\beta \in (0, 1)$), full-fallback spread insulation, exact bottleneck concentration thresholds for $100\%$ retail spread extraction, physical fallback-shock hold-up contagion, ex-ante expected net profit under standby investment ($c_0 \le c_{\mathrm{fb}} \le p + S_{\mathrm{nd}}$), and bilateral hold-up elimination via dual-primary demand splitting.
4. **`ComputeBrokerageSla/MarginFloorCompetition.lean` (13 theorems, 1 lemma):** Zero-switching-cost Bertrand-Edgeworth pure-strategy existence (slack and scarce regimes) and global non-existence across $\mathbb{R}^2$ (intermediate capacity), ceiling-pair and non-ceiling symmetric pure-strategy exclusion boundaries under enterprise migration switching costs, closed-form on-support and globally extended mixed-strategy price CDFs with explicit ceiling and interior demand-expectation links and active-regime shock comparative statics under zero switching costs, and inter-supplier outage correlation thresholds for failover breakdown, intermediate-regime competitive solvency, and default spillover contagion.
5. **`ComputeBrokerageSla/ViabilitySynthesis.lean` (13 theorems):** Modular Master Four-Pillar Brokerage Viability Frontier in the intermediate-capacity regime (evaluating the four sub-model requirements, with Pillar III testing the bargaining price schedule—ex-ante expected random-proposer price or deterministic positive-surplus Nash price—against the margin floor), the Compute Brokerage SLA Trilemma (including raw and truncated physical share caps), minimum physical fallback reserve and maximum SLA penalty caps, dual correlation-versus-diversification impossibility theorems, and constructive rational witnesses proving strict interior viability across every constraint, single-pillar non-redundancy, simultaneous four-pillar knife-edge equality, and complete $2^4 = 16$ Boolean independence.

## Repository Layout

- `ComputeBrokerageSla.lean` — Root library import module
- `ComputeBrokerageSla/*.lean` — Five domain formalization modules (`64` theorems, `2` lemmas)
- `audit.py` — Automated Lean 4 forbidden-token (after comment stripping), zero-warning build, and `#print axioms` audit
- `verify.py` — Independent exact rational (`fractions.Fraction`) verification suite (`11,951` programmatically deduplicated distinct assertion checks mapped across all `66` declarations)
- `main.tex` / `main.pdf` — Self-contained 25-page academic manuscript with full 66-entry formalization traceability table
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` — Lean 4.33.1 and Mathlib build configuration
- `CITATION.cff`, `LICENSE`, `SHA256SUMS.txt` — Citation metadata, dual CC BY 4.0 / MIT license, and release checksums

## Reproduction Instructions

1. **Build the Lean 4 formalization:**
   ```bash
   lake build
   ```

2. **Run the automated formalization and axiom audit:**
   ```bash
   python3 audit.py
   ```
   Scans executable Lean source in every `*.lean` file (after stripping comments) for forbidden tokens, verifies a zero-warning `lake build`, and checks `#print axioms` on all 64 theorems and 2 supporting lemmas against `{propext, Classical.choice, Quot.sound}`.

3. **Run the independent exact rational verification suite:**
   ```bash
   python3 verify.py
   ```
   Executes 11,951 distinct exact `fractions.Fraction` assertion checks—programmatically deduplicated by `(declaration, assertion_id, canonical_inputs)` with zero duplicate calls ($\ge 10$ distinct assertions per declaration)—across all 66 declarations, covering threshold interior/equality/exterior cases, physical `[0, 1]` concentration-share and correlation domains, zero-effort-cost and zero-surplus boundary controls, and all 16 Boolean four-pillar viability profiles.

4. **Compile the LaTeX manuscript:**
   ```bash
   tectonic main.tex
   ```

5. **Verify release file integrity:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```

## License

The manuscript (`main.tex` and `main.pdf`) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). All Lean and Python source code is licensed under the MIT License; see `LICENSE` for details.
