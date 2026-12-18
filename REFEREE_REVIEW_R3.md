# Independent cross-family referee report · R3

**Multi-Supplier GPU Compute Brokerage: SLA Risk-Sharing, Supplier Hold-Up, and Dynamic Margin-Floor Equilibria**

Verdict: REQUEST_CHANGES
Blockers: 2

The Lean proofs, traceability, typesetting checks and manifest pass. Two claims still exceed the evidence. The random-proposer schedule gives an expected price, and the verifier counts successful calls including repeated inputs. Both issues can be corrected without changing the proved inequalities.

I reviewed the 25-page PDF and the package with manifest SHA-256 `97ea2601e45e78523eb9b755382b5d021f6ed0ce11a8edbd8614035cfcbcf536`. Lean paths below are relative to `ComputeBrokerageSla/`.

## R2 verification

| Item | Result | Independent evidence |
|---|---|---|
| A · Bargaining | Partial | `SupplierBargaining.lean:444–488` requires \(c_0\le c_{\rm fb}\le p+S_{\rm nd}\) and proves both gains inequalities and both strict fee comparisons. The R2 capacities \(4/5,1\) give gains \(-1/5,-1\) and fail the cost ordering. Theorems 4.2 and 4.3 separate the singleton IR case from positive-surplus Nash maximization. Section 6 and `ViabilitySynthesis.lean:61–68,91–92` explicitly separate the Pillar III schedule from participation. The negative-gains configuration still passes all four modular tests at \(c_{\rm sys}=321/100\), as intended. The downstream realization claim remains incorrect. |
| B · Switching | Resolved | Theorem 5.5, `main.tex:581–603,898` and `README.md:16` distinguish the ceiling from other symmetric pairs. Under the theorem's hypotheses, the ceiling qualifies at and above the cutoff. Asymmetric pairs are outside the characterization. For \((\bar v,M,K,\tilde c)=(10,10,6,4)\), Lean confirmed the ceiling equilibrium at \(\sigma=1\) and absence of symmetric equilibria at \(1/2\). |
| C · Mixed payoff | Resolved | `MarginFloorCompetition.lean:525–544,584–594` now handles every rival \(q<\bar v\) at the ceiling. In the same market, the residual payoff is 24 and the tie payoff is 30. `verify.py:1203–1214` executes 150 distinct endpoint cases. The abstract, Theorem 5.8, Remark 5.1 and Section 7.3 distinguish the algebraic identities from the informal atomless Borel law and integration argument. |
| D · Monitoring | Resolved | The abstract, Theorems 3.9–3.13, Section 7.1, `README.md:14` and `SlaRiskSharing.lean:296–307,334–345,373–394` qualify strict rent comparisons by positive effort cost and use detection sensitivity. At zero cost the floor contract implements high effort on ties. The low-effort comparison then serves as a hypothetical benchmark. I reproduced the controls in `verify.py:667–722` in Lean. At false-positive rates \(0,1/4,1/2\), rents are \(31/12,3,17/4\) for \(q_d=3/4,c_e=1/2\), and \(7/4\) throughout for \(q_d=1\). Zero effort cost and \(P_H=1\) each give zero rent. |
| E · Coverage | Partial | All 11,975 calls pass. The missing boundaries and physical domains are covered, and the previously highlighted witness, pool and spillover repetitions are fixed. Five other assertion sites alone contain 423 repeated calls. |
| Editorial · Local numbering | Resolved | `MarginFloorCompetition.lean:737,764,798,833` now reads 4.10, 4.11, 4.12, 4.13 in sequence. |

## 1. A · Distinguish expected prices and selected trade from realized outcomes

`main.tex:424,448,518` (PDF pp. 11–13), `SupplierBargaining.lean:18–22,36–40,98–122,438–443`.

Theorem 4.2 correctly identifies the two realized offers and their mean. Section 4.2 subsequently calls the schedule “realized bilateral agreement prices.” This changes the meaning of the spread and margin claims in the sequential game.

Take \(D=K_{\rm fb}=1,\ p=5,\ S_{\rm nd}=1,\ c_0=2,\ c_{\rm fb}=4,\ \beta=1/2\). The cost ordering holds and surplus is 2. The supplier offers 4 and the broker offers 2. Their mean \(w^*=3\) occurs with probability zero. With \(F=1/2\) and \(\underline m=3/2\), the schedule meets the floor exactly. The two realized net profits are \(1/2\) and \(5/2\), so the broker misses the floor half the time.

Theorem 4.11 also infers that “bilateral trade occurs rather than disagreement” from weakly nonnegative gains. Keep the example but take \(c_0=c_{\rm fb}=3\) and compare \(K_1=4/5,\ K_2=1\). At \(K_2\), disagreement pays the broker 2 and the supplier 0. The only mutually acceptable price is 3. A supplier proposal of 4 or a broker proposal of 2 leads to disagreement and gives the proposer exactly the same payoff as proposing 3. Responder acceptance on ties leaves this proposer indifference intact. I checked these payoff equalities against the Lean definitions.

**Correction.** Describe \(w^*\) as the ex-ante expected price under the accepted offers of Theorem 4.2, or as the deterministic Nash solution on positive surplus. State the standby result for expected net profit. At zero surplus, specify selection of the accepted optimal proposals or say agreement is feasible. The profit comparison survives because the broker earns the same amount under disagreement at that boundary. Align the Lean summaries and PDF.

## 2. E · The distinct assertion count is overstated

`verify.py:5–16,109–120,206–246,450–486,733–740,809–815,855–864,1837–1873`, `README.md:24,46`, `main.tex:39,902` (PDF pp. 1 and 22).

I instrumented `CheckTracker.check` in memory with the shipped seed 20261217. I counted each assertion site separately and retained its declaration, assertion message and exact mathematical inputs. Different assertions on the same witness count separately. Loop counters and unrelated locals do not distinguish identical tests.

| `verify.py` call | Inputs retained in addition to assertion identity | Calls | Distinct | Repeats |
|---|---|---:|---:|---:|
| 234 · Pointwise slackness | Supplier count, all capacities and costs, demand, reference dispatch, shadow price, alternative dispatch, component index | 1,408 | 1,182 | 226 |
| 241 · LP optimality | Same full instance and dispatches, without component index | 360 | 303 | 57 |
| 481 · Critical penalty | \(w_1,r_2,\pi_1,\phi,w_2,\pi_2,S_{\rm sub}\) | 120 | 40 | 80 |
| 809 · Hold-up monotonicity | \(p,S_{\rm nd},c_0,c_{\rm fb},\beta\), fixed shares \(1/5,3/5\) | 75 | 60 | 15 |
| 859 · Extraction threshold | \(p,S_t,c_0,c_{\rm fb},\beta\) | 225 | 180 | 45 |

These five sites put an **upper bound of 11,552** on distinct checks across the suite. This is a bound, not a certified replacement total. For example, iterations 0, 20 and 40 at line 481 all test \((2,1/4,1/10,1/2,5/2,1/10,10/3)\). The outer penalty varies but this assertion uses `s_sub`. In the first LP instance the second and third alternatives both equal the reference dispatch \((17/20,0,0)\). The outer demand varies at lines 809 and 859 but enters neither assertion.

**Coverage that passed.** The routing band has 24 cases at each of five positions and the rescue window has 60 each. Proposer tests include 75 positive and 10 zero-surplus cases. The trilemma has 13 post-cutoffs below one, one at equality and four above. Both sets of 225 physical shares and both sets of 135 failover and solvency correlations lie in \([0,1]\). Pool compression uses 75 distinct inputs and contagion uses 135. Each fixed witness has ten different assertions. I reproduced all six witness slack profiles and all 16 Boolean patterns.

**Correction.** To retain the distinctness claim, count explicit assertion IDs paired with canonical mathematical input tuples and prevent duplicates from incrementing the count. Generate fresh cases where needed, then publish the measured total. Alternatively, describe the current result consistently as 11,975 successful exact assertion executions with repeated inputs. Refresh the PDF and manifest after edits.

## Independent release checks

| Check | Result |
|---|---|
| `lake build` | Exit 0, 3,017 jobs, zero warnings and errors. All six Lean files also elaborated separately via stdin without diagnostics. |
| `python3 audit.py` | Exit 0, 100% pass, zero forbidden executable tokens. The isolated audit produced the same `lean_check.log` SHA-256 as the original, `64bf625d5071b404d6a234243dd03bdf3a7022cbc55fe3ee333b4a55efabed69`. |
| Independent Lean queries | 64 theorems and 2 lemmas. All 66 fresh axiom queries returned exactly `propext`, `Classical.choice` and `Quot.sound`. All 19 supplementary stdin examples passed. |
| `python3 verify.py` | Exit 0, zero assertion failures. Module totals 3,667, 2,631, 2,185, 3,115 and 377. Minimum ten calls per declaration. Distinctness fails as detailed above. |
| Traceability | 66/66 unique case-sensitive matches by kind, identifier, TeX label, module and printed number. Each PDF identifier occurs once in its heading and once in the appendix. Executed Python keys agree with the module assignments. |
| `main.log` and `pdftotext main.pdf -` | Zero overfull horizontal or vertical boxes, undefined references or citations, double question marks or requested internal leak matches. Twelve underfull horizontal boxes are outside the gate. The leak scan also passed on the manifest text inputs. |
| `sha256sum -c SHA256SUMS.txt` | 16/16 passed. |

I used the supplied environment and lowered CPU priority throughout. The build and audit ran with read-only inputs and an in-memory workspace for output. No GPU work or typesetting was performed. This report is the only persistent review output.
