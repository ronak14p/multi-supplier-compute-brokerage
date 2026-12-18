# Independent cross-family referee report · R1

**Multi-Supplier GPU Compute Brokerage: SLA Risk-Sharing, Supplier Hold-Up, and Dynamic Margin-Floor Equilibria**

Verdict: REQUEST_CHANGES
Blockers: 12

The Lean development compiles cleanly and every named proof passes the axiom check. The principal release risks are economic claims beyond the proved statements, two incorrect descriptions of rational witnesses, and overstated test coverage. In particular, the solvency formula can classify an insolvent broker as solvent when applied outside the intermediate-capacity regime. The simultaneous equality witness survives independent recalculation.

I group related occurrences under one correction each. Locations refer to the supplied release with manifest SHA-256 `6ab4f933fe7097ffe5085249cdcd0276336ce515979780d0c317fa8a9a3e6c4d`. Lean file names below are relative to `ComputeBrokerageSla/`. Theorem numbers follow the rendered PDF.

## Required corrections

### 1. Restrict equilibrium interpretations to the regime where the profit formula applies

**Locations** — `main.tex:591–631,659–667,683–706,709–719,730–746`, `MarginFloorCompetition.lean:57–67,373–380,545–550,631–636`, `ViabilitySynthesis.lean:64–73,79–98,152–163,227–236,273–282`.

Theorem 5.12 uses only \(K<M\) for capacity. That makes division legal, but \((\bar v-c)(M-K)\) is the intermediate-regime profit. Set \(M=10,K=3,\bar v=10,c=6,F=20\). The cost follows from \(w=4,\delta=r_2=\rho=0,\pi=1/2,\phi+w_2=2,S=4\). The formula gives 28 and passes the overhead test. At the scarce-capacity equilibrium in Theorem 5.3 each broker earns 12 and fails it. In fact 12 is an upper bound on any operating profit here. Likewise Theorem 5.9 allows \(M=10,K=6,\bar v=10,c_1=6,c_2=11\). The second “width” is \(-1/3\), and the profit expression is \(-4\) despite the option of zero sales. Lean verifies these numerical discrepancies.

**Fix** — Keep the unrestricted algebraic lemmas as such. For equilibrium claims, impose zero switching costs, \(M/2<K<M\), and cost strictly below the ceiling in each compared state, or use regime-specific payoffs. Carry the distinction into Pillar IV, the trilemma, the cap and the impossibility results. The master iff is valid for the stated conjunction of tests. It does not construct a joint game or link the offered transfer to the negotiated price.

### 2. The random-proposer result assumes the offers and proves a price identity

**Locations** — `main.tex:39,398–440`, `README.md:15`, `SupplierBargaining.lean:9–12,75–116`, `verify.py:376–379`.

In `random_proposer_spe_wholesale_price`, hypotheses `hsup` and `hbrk` fix the two offers. There is no acceptance strategy, tie rule, deviation test, or surplus condition. Even with \(D=K_{fb}=1,p=5,c_0=3,c_{fb}=2,S_{nd}=1,\beta=1/2\), the hypotheses hold with offers 2 and 3. The supplier would lose 1 at the first offer, and the broker prefers disagreement at the second. The calculation still returns \(5/2\). Theorem 4.3 separately proves genuine global maximization on the individually rational set with positive gains. Even in that regime, the expected price and the realized random offers are different objects.

**Fix** — Describe Theorem 4.2 as a conditional expected-price identity and state the positive-surplus conditions when connecting it to 4.3. Alternatively formalize the game, acceptance at indifference, sequential best responses and the resulting expected price. Align the abstract, README, docstrings and test name.

### 3. The switching-cost result is narrower than an existence characterization

**Locations** — `main.tex:39,64,575–586`, `README.md:16`, `MarginFloorCompetition.lean:12–14,40–55,307–366`.

Theorem 5.5 correctly characterizes the ceiling pair and rules out symmetric pairs below the ceiling. Its conclusion has no quantifier excluding asymmetric equilibria when the cutoff fails, or symmetric pairs above the ceiling. The global nonexistence proof in Theorem 5.4 concerns another demand function. The mixed-price results use zero switching costs.

**Fix** — State the exact ceiling-pair criterion and symmetric exclusion throughout, or supply the remaining deviation cases for the full existence claim. Spell out the zero-demand branch above the ceiling and the priority of the rival-above-ceiling branch in the switching demand rule. Separate the zero-switching mixed results in the abstract.

### 4. Distinguish the mixed-payoff calculation from a formal mixed Nash construction

**Locations** — `main.tex:39,64,591–623,853`, `MarginFloorCompetition.lean:20–36,69–79,405–414,470–478`.

Lean proves endpoint values, range and strict monotonicity on the support, followed by optimality for a separately defined piecewise payoff. The rational function itself is only an on-support CDF formula. For example, at \(M=10,K=6,c=4,\bar v=10\) the lower endpoint is 8 and the raw formula at 6 gives \(-3\). No theorem derives `mixedExpectedProfitAgainstCDF` from the original demand and a rival probability law, or proves a mixed Nash predicate. Strict increase alone does not rule out atoms. The formula is continuous on the support because its denominator is positive there.

**Fix** — Extend by 0 below the support and 1 above, explain continuity and zero tie mass, derive the expected payoff from the winning and residual quantities, and use linearity for mixed deviations. Explicitly identify those steps as informal if retaining the current Lean scope. Otherwise formalize them before claiming complete verification of the mixed game.

### 5. The “interior” witness binds limited liability

**Locations** — `main.tex:65,763,771,781–786`, `README.md:17`, `ViabilitySynthesis.lean:350–379`, `verify.py:800–810,822`.

For \((w,\tau)=(8,6)\), \(w-\tau-c_0=0\). Even an arbitrarily small decrease in \(w\) breaks Pillar II. Theorem 6.8 proves viability and strict slack specifically for I and IV. The table says “Strict slack on all 4 pillars.” The Python assertion checks four Booleans.

**Fix** — Narrow the label to the proved slack or use a strict witness. Keeping row 1 otherwise fixed, \(w=81/10,\tau=6,\rho=1/9\) gives slacks \((4,1/10,1/10,40,2)\) for I, IC, payment floor, III and IV, with positive clawback. I checked these values exactly. State all strict inequalities in Lean and test them separately. Preserve the other rows when changing inherited configurations.

### 6. The “IC only” witness violates two constraints

**Locations** — `main.tex:773,797–802`, `ViabilitySynthesis.lean:401–419`, `SlaRiskSharing.lean:51–58`, `verify.py:814,824`.

At \((5,4)\), IC slack is \(-1/10\) and limited-liability slack is \(5-4-2=-1\). Negating the conjunction in Pillar II conceals the second failure. The single-pillar failure remains valid.

**Fix** — Say that both components fail or change the offer to \((13/2,4)\). This keeps IC slack at \(-1/10\), gives payment slack \(1/2\), and gives system cost \(13/2\) with the other pillars satisfied. Assert LL and failed IC separately, and update the witness arithmetic and Python.

### 7. Four single-failure examples do not prove complete Boolean independence

**Locations** — `main.tex:65,757–776,789–832`, `ViabilitySynthesis.lean:363–487`, `verify.py:760–826`.

The six configurations cover five distinct truth patterns. They establish nonredundancy of each conjunct and simultaneous feasibility. Complete Boolean independence also needs the eleven remaining patterns.

**Fix** — Use “each pillar is necessary independently of the other three” or add a full construction. I verified all 16 patterns as Lean examples through standard input and independently with the Python evaluators. Start from `witnessKnifeEdgeConfig`, fix \(\bar v=10,\rho=0\), and take the Cartesian product below, with \(w=11/2+3\tau/10\). Then \(w_{eff}=11/2\) and \(c_{sys}=67/10\) throughout.

| Pillar | False setting | True setting |
|---|---:|---:|
| I | \(p=8\) | \(p=10\) |
| II | \(\tau=4\) | \(\tau=5\) |
| III | \(K_{fb}=0\) | \(K_{fb}=10\) |
| IV | \(K=18\) | \(K=15\) |

These additional proofs were ephemeral referee checks. The submitted library contains the six original witnesses.

### 8. Correct the strictness and functional form of the agency-rent claims

**Locations** — `main.tex:39,49,323–330,346–371,842,849`, `SlaRiskSharing.lean:60–71,216–228,296–303,334–341`.

Theorem 3.9 gives nonnegative rent. Strict positivity requires \(c_e>0\) and \(P_H<1\). The allowed \(c_e=0\) gives zero even with noisy monitoring. At \(q_d=1\), rent is independent of the false-positive rate. At \(q_d<1\) and positive effort cost the increase is nonlinear. Holding the witness primitives fixed except for \(\alpha=0,1/4,1/2\), rents are \(31/12,3,17/4\). Equal steps produce unequal increments, contradicting “in direct proportion.” The model has no capital requirement variable.

**Fix** — State the strict hypotheses of Theorems 3.10–3.11, use detection sensitivity for \(q_d\), and describe the nonlinear increase. Retain weak IC and explicitly assume high effort on ties for implementation at the minimum. Treat the capital and risk-aversion extensions as conjectures unless separately modeled.

### 9. Independence of infrastructure is not necessary for solvency or risk reduction

**Locations** — `main.tex:634–667,743–754,776,821–832,844`, `MarginFloorCompetition.lean:582–587,631–636`, `ViabilitySynthesis.lean:273–317,471–479`.

The paper's own knife-edge witness has \(\rho=1/9>0\), joint outage \(1/50<1/10\), and competitive profit equal to overhead. The strict example in correction 5 also has positive correlation and covers overhead strictly. The impossibility results concern violations of specific thresholds. They do not require zero correlation.

**Fix** — For \(0<\pi<1\), joint risk is below the marginal risk exactly when \(\rho<1\) in the stated range. State the separate solvency cutoff \(\rho\le\rho^{solv}\) in the valid market regime and distinguish it from the cost comparison of Theorem 5.11.

### 10. Respect physical bounds when interpreting the algebraic thresholds

**Locations** — `main.tex:398–404,502–507,709–727`, `SupplierBargaining.lean:309–322`, `ViabilitySynthesis.lean:152–163,199–208`.

Theorem 4.10 allows \(\xi>1\), which produces negative backup capacity and a share above 1. The Lean comment already states the intended upper bound. Theorem 6.3 strictly decreases a raw cutoff, but the largest feasible share can stay at 1. Take \(p=10,\underline m=1,F/D=1,c_0=2,c_{fb}=6,\beta=1/2,S_1=1,S_2=2\), with \(\pi=1/10,\rho=0,M=20,K=15\). The raw bounds fall from \(8/5\) to \(4/3\), leaving all physical shares feasible both times.

**Fix** — Use \(0<\xi\le1\) for physical shocks. Name the raw bound as such. For \(h^{max}\ge0\), the largest feasible share is \(\min(1,h^{max})\) and the smallest reserve is \(\max(0,D(1-h^{max}))\). A negative cutoff means no feasible share. Restrict strict economic claims to the range in which the cap changes.

### 11. Correct theorem direction, proof arithmetic and printed references

**Locations** — `main.tex:13–17,61,65,107–112,205–213,257–265,303–308`, `MeritOrderRouting.lean:70–78,330–366`, `SlaRiskSharing.lean:76–80,151–172`.

* Theorem 2.4 is titled “Aggregate Capacity Sufficiency.” Its implication and Lean symbol `demand_feasibility_necessary_capacity` prove necessity. Rename the heading unless the converse is added.
* The proof of 2.13 says multiplication by \(D_1D_2\) gives a quotient still divided by \(D_1D_2\). The multiplied difference equals \([(c_2-c_1)K_1-F](D_2-D_1)\). Remove the denominator or describe the unmultiplied difference.
* Proofs 3.1 and 3.6 append an unconditional \(\le0\) to a cost difference whose sign is precisely the question. For 3.6 use \(\pi_1=\pi_b=1/2,k=0,S=r_b=1\), giving \(+3/4\). The same positive difference occurs in 3.1 with \(r_2=S=1,\pi_1=\pi_2=1/2,\phi=w_2=0\). End each identity before the inequality and then state when it is nonpositive.
* Shared definition numbering makes the PDF read Lemma 2.3, Theorems 2.4–2.16 and Theorems 6.2–6.13. Lines 61 and 65 hard-code different ranges. Use label references as in the appendix. Also change “exceeds” at `SupplierBargaining.lean:252–254` to “is at least.” Theorem 4.8 includes equality at \(h^{crit}=1\).

### 12. The Python suite does not cover every advertised theorem and boundary

**Locations** — `README.md:46`, `main.tex:39,853`, `verify.py:3–11,44–121,158–197,272–279,427–469,596–613,799–873`.

The total of 17,023 is reproducible. It counts successful assertion calls, including repeated inputs and consequences of earlier assertions. Specific gaps follow.

* Lines 104–121 test the reversal threshold alone. There is no two-supplier dispatch optimization test (2.6). Lines 186–197 test the concentration cap alone, omitting the myopic-versus-robust price band (2.14).
* Demand is generated below capacity before line 56. Off-margin checks at lines 96–102 occur only when the alternative is unchanged. Add distinct co-optimal allocations with marginal ties and independently enumerate feasible small dispatches.
* Lines 272–279 test the pass-through inequality without the gains. Lines 428–443 repeat six identical compression comparisons 70 times. Line 469 omits the price savings. The mixed payoff test checks only the lower off-support branch, and the outage endpoint tests omit strict monotonicity.
* Lines 822–826 miss the strictness and LL defects. Lines 828–873 compare the master predicates and minimum reserve, with 500 logically redundant global checks after tuple equality. There is no paired-penalty trilemma test (6.3) or unified penalty-cap test (6.5).

**Fix** — Add targeted cases with equality and both sides of each threshold, including independent checks of witness components. Publish a theorem-to-test map and refresh counts, or describe the existing suite as selected exact rational checks across the five modules. Use “assertions” for the count and avoid claiming independent coverage of every result.

## Verification record

All commands ran from the designated directory with the supplied environment and lowered CPU priority. No GPU work was used. I reviewed the existing typesetting log and PDF without recompiling. The audit writes a log unconditionally, so I isolated that path in a disposable mount. The initial read-only setup prevented its final log write after all checks passed. The successful rerun with a writable in-memory log exited 0 and reproduced the existing log's SHA-256 exactly. No release files or existing logs were edited.

| Check | Independent result |
|---|---|
| `lean --version`, `lake build` | Lean 4.33.1, exit 0, 3,017 jobs, 0 errors and 0 warnings. Mathlib input revision v4.33.1. |
| `python3 audit.py` | Exit 0 on isolated rerun. 62 theorems and 2 lemmas verified. |
| Independent recursive source and kernel checks | Six Lean files outside the dependency/build tree. Each also re-elaborated individually via `lake env lean --stdin` with exit 0 and no diagnostics. Fresh `#print axioms` reports for all 64 each contained exactly `propext`, `Classical.choice`, `Quot.sound`. |
| Token scan | Zero prohibited constructs or linter suppressions in code. Three raw matches for “partial” are English in docstrings at `SupplierBargaining.lean:47,373` and `ViabilitySynthesis.lean:200`. Say “in executable Lean source after stripping comments” at `main.tex:853`. |
| `python3 verify.py` | Exit 0. Counts in module order were 6,807, 3,070, 2,421, 3,390 and 1,335. Total 17,023, zero failures. Seed 20261217. A second count found 76 distinct assertion messages. |
| Additional checks | 20 ephemeral Lean examples passed, including the full Boolean construction, witness constraints and profit counterexamples. Exact rational arithmetic independently reproduced the six rows. |
| Paper mapping | All 64 headings, labels, appendix references, module names, declaration kinds and case-sensitive identifiers matched one-to-one after expanding the underscore macro. No separate proposition or corollary environments. |
| PDF and log | 22 pages. Zero overfull horizontal or vertical boxes, zero unresolved references or citations, zero literal double question marks in extracted text. Eight underfull horizontal boxes, outside the specified failure criteria. |
| Integrity and disclosure | `sha256sum -c SHA256SUMS.txt` passed 16/16. Independent file inventory matched exactly apart from the manifest itself and requested exclusions. The specified PDF grep and source/document search found 0 matches. The broader path and internal-name scan was also clean. |
| Metadata and scope | Title, author, date and licensing agree across README, citation metadata and license. CC BY 4.0 for the paper and MIT for code. Scope stays with multi-supplier GPU brokerage. No hardware ownership/depreciation model, futures delivery or clearing, single-cluster VCG scheduling, or federated cooperative pool. |

### Mathematical coverage by module

| Paper range | Lean declarations | Assessment |
|---|---:|---|
| 2.3–2.16 · MeritOrderRouting | 13 theorems, 1 lemma | Complementary slackness and equal totals give a true optimality certificate. The zero-sum argument pins only off-margin quantities. Worst shock is attained, the price band is closed below and open above, and the demand-band proof handles either slope and coincident endpoints. |
| 3.1–3.13 · SlaRiskSharing | 13 theorems | Rescue and effort windows have strict lower and weak upper endpoints. Positive divisors are explicit. The LL contract proof compares every feasible alternative. The remediation payoff expression at lines 184–186 has a common additive term that cancels, giving the stated supplier difference. |
| 4.1–4.12 · SupplierBargaining | 12 theorems | The weighted AM–GM argument uses arbitrary real interior weights and nonnegative surplus terms, including IR endpoints. Extraction, reservation and split formulas hold for the schedule. The split is a bilateral comparison with fallback available per tranche, with no guarantee of simultaneous recovery of both tranches. |
| 5.1–5.13 · MarginFloorCompetition | 12 theorems, 1 lemma | Pure Bertrand–Edgeworth proofs cover real deviations, both off-diagonal orderings and a strict tie undercut. The switching threshold includes equality. The CDF algebra and strict breakdown versus weak solvency signs check out within their interpretation limits above. |
| 6.2–6.13 · ViabilitySynthesis | 12 theorems | The master theorem rewrites four separate conditions using valid positive divisors. The cap combines I and IV only. Both impossibility results follow from violated cutoffs. The exact simultaneous boundary witness is sound. |

The library contains substantial arguments and also elementary rearrangements and closed numerical proofs. The count measures named declarations, not 62 equally deep results. I found no contradictory premise set needed to obtain a principal theorem and no proof hole. The offer assumptions and pre-defined mixed payoff explain why the economic interpretation needs careful limits. The Python work is independent of Lean and includes useful exact checks of shock vertices, alternative contracts, pure deviations and rational Nash products using integer powers. Those strengths are compatible with the coverage gaps in correction 12.

### Independent witness arithmetic

Slacks are left after paying the required margins or overhead. IC uses high-effort utility minus low-effort utility. LL is the payment slack \(w-\tau-c_0\), with positive clawback in every row.

| PDF row | System cost | Bargained price | I | IC | LL | III | IV |
|---|---:|---:|---:|---:|---:|---:|---:|
| 6.8 | 37/5 | 4 | 6 | 1/10 | 0 | 40 | 3 |
| 6.9 | 73/10 | 4 | −5 | 0 | 0 | 28 | 7/2 |
| 6.10 | 5 | 4 | 30 | −1/10 | −1 | 40 | 15 |
| 6.11 | 67/10 | 21/2 | 3 | 0 | 0 | −35 | 13/2 |
| 6.12 | 38/5 | 4 | 4 | 0 | 0 | 40 | −3 |
| 6.13 | 34/5 | 34/5 | 0 | 0 | 0 | 0 | 0 |

For the next review, synchronize the manuscript, formal statements, witness definitions, Python assertions and README. Regenerate the PDF and checksums after the corrections, then rerun the release checks against that version.
