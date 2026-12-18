# Independent cross-family referee report · R4

Verdict: APPROVE
Blockers: 0

Lane 2 sign-off complete, with both R3 findings resolved and 0 blockers. The reviewed SHA-256 of `SHA256SUMS.txt` is `317211ecf97484aa80eb9fa0e2a623490a767e0116458130cb70d9ebfedd90ee`.

## R3 verification

| Item | Result | Evidence |
|---|---|---|
| A · Bargaining | Resolved | Theorem 4.2 gives the ex-ante mean under the accepted optimal proposals. At zero surplus the sole mutually acceptable price permits agreement and proposers remain indifferent to disagreement. On positive surplus the mean equals the deterministic Nash price of Theorem 4.3. Section 4.2 applies the comparisons in expectation, Theorem 4.11 compares expected net profit, and Pillar III separately identifies the limits of the schedule test. |
| E · Distinct checks | Resolved | I independently counted 11,951 calls and 11,951 distinct triples with `duplicate_skips == 0`. The total agrees with `main.tex:39,902`, PDF pp. 1 and 22, and `README.md:24,46`. All R3 boundary and physical-domain controls passed. |

### Bargaining evidence

I compared `SupplierBargaining.lean:18–26,40–46,103–128,444–464` and `ViabilitySynthesis.lean:61–68,91–94` with `main.tex:424,432,448,518,724`, PDF pp. 11–13 and 18, and `README.md:15,17`. The README conditions the mean on accepted optimal offers. Theorem 4.2 and the bargaining module explain the indifference at zero surplus. Pillar III tests the schedule, leaving individual offer outcomes and spot participation separate.

Both R3 examples passed fresh Lean checks via stdin. With equal proposer probabilities, offers 4 and 2 yield mean 3 and realized net profits 1/2 and 5/2. The expected profit meets the 3/2 floor exactly. At zero surplus, agreement at 3 and disagreement give identical payoffs of 0 to the supplier and 2 to the broker.

### Independent verifier replay

I intercepted every call before the tracker updated its counters using seed 20261217. I normalized exact numbers and expanded frozen configuration records in memory. The key combines the declaration, a stable assertion message and the full mathematical input tuple. The 92 call sites use 146 declaration/message pairs. Only the six fixed witnesses vary their labels at a single site, each for ten separate assertions. A separate synthetic test confirmed that equivalent fractions count once and leave both the suite and declaration totals unchanged on repetition.

| R3 site in current `verify.py` | Calls | Distinct inputs |
|---|---:|---:|
| 319 · Pointwise slackness | 1,424 | 1,424 |
| 327 · LP optimality | 360 | 360 |
| 598 · Critical penalty | 120 | 120 |
| 948 · Hold-up monotonicity | 75 | 75 |
| 1001 · Extraction threshold | 225 | 225 |

I reconstructed these five keys from the caller's mathematical variables. Each of 90 LP instances has four distinct feasible alternatives. The penalty key uses the actual subthreshold penalty. The two bargaining keys omit outer demand.

The unit of distinctness is a full assertion input. At `verify.py:749,768`, two and three pairs respectively differ only in base cost. I retained that cost because it is an explicit argument of both Lean declarations and part of the modeled environments (`SlaRiskSharing.lean:300–305,338–343`). The rent and clawback formulas are invariant to it, so these pairs share arithmetic.

I counted 24 routing and 60 rescue cases at each of five positions, 75 positive-surplus and 10 zero-surplus proposer cases, and 13/1/4 trilemma cutoffs below/at/above one. Both share grids contain 225 values each. Failover correlation, solvency correlation and spillover each have 135 values. All five grids stay in [0, 1] and split evenly below, at and above their cutoffs. The replay retained 75 pool cases, 150 mixed ceiling cases and the zero-effort and perfect-detection controls. Independent pillar evaluation reproduced the six fixed witness profiles and all 16 Boolean patterns.

## Independent release checks

| Check | Result |
|---|---|
| `lake build` | Exit 0, 3,017 jobs, 0 errors and 0 warnings. |
| `python3 audit.py` | Exit 0, 100% pass. Six Lean files, 64 theorems, 2 lemmas, 0 forbidden tokens. All 66 axiom lists contain exactly `propext`, `Classical.choice` and `Quot.sound`. |
| `python3 verify.py` | Exit 0, 0 failures. Module totals in order were 3,643, 2,631, 2,185, 3,115 and 377. All 66 declarations have at least ten checks. |
| Traceability | 66/66 exact case-sensitive matches across Lean, TeX headings and labels, PDF headings and appendix rows. Each PDF identifier occurs twice. Layout-preserving extraction separates nearby equation symbols from wrapped identifiers in Theorems 3.12 and 3.13. |
| `main.log` and `pdftotext main.pdf -` | 25 pages. Zero overfull horizontal or vertical boxes, undefined references or citations, double question marks or requested internal leak matches. The log has 12 underfull horizontal boxes outside the gate. |
| `sha256sum -c SHA256SUMS.txt` | 16/16 passed. |

I used the supplied environment, lowered CPU priority and no GPU. The build and audit used read-only package inputs with in-memory output. The fresh and original `lean_check.log` both hash to `64bf625d5071b404d6a234243dd03bdf3a7022cbc55fe3ee333b4a55efabed69`. This report is the only persistent output.
