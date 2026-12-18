# Independent cross-family referee report · R2

**Multi-Supplier GPU Compute Brokerage: SLA Risk-Sharing, Supplier Hold-Up, and Dynamic Margin-Floor Equilibria**

Verdict: REQUEST_CHANGES
Blockers: 5

All 66 named proofs passed kernel and axiom checks. The corrected witnesses, including all sixteen Boolean profiles, check out. Five issues remain in the interpretation of bargaining, the descriptions of switching and monitoring, the scope of the mixed-payoff link, and the test-coverage claim. None requires discarding the proved algebra.

I reviewed the package with manifest SHA-256 `052dceb00b7a1d2d5c7ea8424ce7402bd1edf2738a0696dbd5735e7f251c1f49`. Numbers below refer to the current 24-page PDF. Lean paths are relative to `ComputeBrokerageSla/`.

## R1 verification matrix

| R1 | Result | Independent verification |
|---|---|---|
| 1 | Resolved | Theorems 5.10, 5.13 and 6.1–6.5 use the intermediate market where needed. Pillar IV explicitly requires both strict capacity bounds and active cost. Positive overhead forces strict activity on the solvent side. At \(M=10,K=3,\bar v=10,c=6,F=20\) the raw 28 versus actual 12 discrepancy persists only outside the guard. At \(K=6,c_2=11\) the raw width \(-1/3\) and profit \(-4\) are excluded. Equality at either capacity boundary or the cost ceiling fails Pillar IV. |
| 2 | Partial | Theorem 4.2 now proves both proposer optima with acceptance on ties and nonnegative gains. Theorem 4.3 uses positive gains. The negative-gains example still affects later economic uses of the formula. See A. |
| 3 | Partial | The four branches and their priority agree in the paper, Lean and Python. Theorem 5.5 excludes every symmetric non-ceiling pair and gives the correct weak ceiling cutoff. Section 7.2 still overstates exclusion. See B. |
| 4 | Partial | At \((\bar v,M,K,c)=(10,10,6,4)\) the support starts at 8. The raw value at 6 is \(-3\), the extension gives 0, and the values at 8, 9, 10 and 11 are \(0,3/5,1,1\). Continuity, zero tie mass and informal integration are explained. The actual-demand link lacks a usable ceiling case. See C. |
| 5 | Resolved | Theorem 6.7 uses \((81/10,6,1/9)\) for offer, clawback and correlation. All five slacks below are positive and the clawback is positive. The old offer \((8,6)\) had zero payment slack. |
| 6 | Resolved | Theorem 6.9 separates LL from failed IC. Changing \((5,4)\) to \((13/2,4)\) moves payment slack from \(-1\) to \(1/2\) at unchanged IC slack \(-1/10\). |
| 7 | Resolved | Theorem 6.13 case-splits on four Booleans. Independent enumeration recovered 16 distinct profiles, LL throughout, \(w_{eff}=11/2\), \(c_{sys}=67/10\) and \(10<K<20\). |
| 8 | Partial | Theorems 3.9–3.11 and their proofs now give the relevant signs and nonlinear formula. High effort on ties is explicit, and capital and risk-aversion extensions are conjectural. The summaries omit positive effort cost. See D. |
| 9 | Resolved | Theorems 5.11–5.13 distinguish strict risk reduction for \(\rho<1\), strict cost disadvantage for \(\rho>\rho^{fail}\), and solvency for \(\rho\le\rho^{solv}\). At \(\rho=1/9\), joint risk is \(1/50<1/10\) with strict or binding solvency in rows 1 and 6. At 1, joint risk equals the marginal risk. |
| 10 | Resolved | Theorem 4.10 requires \(0<\xi\le1\). Full loss gives share 1, while \(\xi=2,K_{fb}=D\) would give 2 and is excluded. Theorems 4.9, 6.2 and 6.3 distinguish negative, interior and capped cutoffs. R1's \(8/5\) to \(4/3\) gives physical cap 1 and minimum reserve 0 both times. |
| 11 | Resolved in print | Theorem 2.2 states necessity. Theorem 2.11 uses the unmultiplied quotient. Both 3.1 and 3.6 allow the R1 cost differences of \(+3/4\). Theorem 4.8 includes equality, also in the Lean comment. Section 1.2 and the appendix use the current printed ranges. Two duplicate local docstring numbers are noted below. |
| 12 | Partial | All 66 declarations have executed exact checks. The advertised universal boundary coverage and implication of distinct tests are unsupported. See E. |

## Required changes

### A. Carry the trade condition into later equilibrium interpretations

`main.tex:400–432,450,508–527,716–739`, `SupplierBargaining.lean:96–112,176–185,426–437`, `ViabilitySynthesis.lean:61–65,88–106`.

With \(D=K_{fb}=1,p=5,c_0=3,c_{fb}=2,S_{nd}=1,\beta=1/2\), disagreement pays the broker 3 and total gains are \(-1\). The new Theorem 4.2 correctly excludes this. Its price schedule still returns \(5/2<c_0\). The supplier would lose 1 at offer 2 and the broker would receive only 2 at offer 3. Neither accepts the other's required participation constraint at a common price.

This can reverse the comparative static of Theorem 4.11 when interpreted as realized ex-ante profit. Keep these primitives, take \(r_{fb}=3>2=\beta(p+S_{nd}-c_{fb})\), and compare fallback capacities \(4/5\) and 1. The schedule gives net profits \(-3/10\) and \(-1/2\). At both capacities the disagreement payoff \(4K_{fb}-1\) exceeds the entire available surplus of 2. Hence disagreement occurs, and profit after reservation fees **rises** from \(-1/5\) to 0. The Lean theorem correctly compares its defined schedule.

I also checked in Lean that all four tests can pass at the R1 negative-gains point. Set \(S=1,\underline m=0,F=1/4\), moral-hazard tuple \((3,0,1/10,3/10,1,0)\), offer \((3,0)\), \(\bar\delta=r_2=\phi=\rho=0,w_2=2,\bar v=5,M=2,K=3/2\). Then \(c_{sys}=321/100\). The modular iff remains correct. Passing it does not ensure a feasible spot agreement.

**Correction.** Require nonnegative gains at each compared state for equilibrium pricing, or explicitly restrict downstream results to schedule comparisons outside that domain. A sufficient standing condition under \(c_{fb}<p+S_{nd}\) is \(c_0\le c_{fb}\). State that Pillar III alone does not test participation. Distinguish the positive-surplus Nash theorem from the zero-surplus singleton IR case, where both offers coincide.

### B. Correct the switching-cost summary

`main.tex:579–600,890`, `MarginFloorCompetition.lean:49–53,331–340`.

Section 7.2 says “symmetric pure-strategy exclusion under \(\sigma>0\).” With \((\bar v,M,K,c)=(10,10,6,4)\) the cutoff is 1. I instantiated the Lean result to prove that \((10,10)\) is an equilibrium at \(\sigma=1\) and that none is symmetric at \(\sigma=1/2\). At \(\sigma=2\), own/rival prices \((11,12),(10,11),(8,10),(10,8),(10,9)\) give demands \(0,6,6,4,5\) respectively.

**Correction.** State that positive switching costs exclude non-ceiling symmetric pairs under Theorem 5.5's assumptions. A symmetric equilibrium exists exactly at or above the cutoff. Leave asymmetric pairs outside this characterization.

### C. Close the ceiling case of the mixed demand link

`main.tex:636–656,894`, `MarginFloorCompetition.lean:515–537,577–603`, `verify.py:1051–1064`.

The last conjunct of Theorem 5.8 requires \(p<p_{win}\le\bar v\). At \(p=\bar v\) no such price exists. This conditional statement is true but gives no relation to actual demand there. Python puts the ceiling in the list and then skips it with `if p_test < v_bar`. Theorem 5.9 proves indifference for the defined schedule at the endpoint. For the numerical example the ceiling earns 24 against every strictly cheaper rival, while a tie would earn 30. Zero tie mass matters.

**Correction.** Add the residual-only endpoint identity for every \(q<\bar v\), or drop the unused upper bound on the winning representative and permit a hypothetical zero-weight price above the ceiling. I proved the general endpoint identity via stdin by rewriting Theorem 5.9 at \(\bar v\) and simplifying actual demand to \(M-K\). Alternatively give that one-line derivation informally and narrow the formal-scope claim. Include a direct endpoint test and limit “complete mathematical development” to the algebraic statements, with the probability-law and integration steps identified as informal.

### D. Keep positive effort cost in all strict rent claims

`main.tex:39,323–334,349–378,883`, `README.md:14`, `SlaRiskSharing.lean:296–302,333–341`, `verify.py:550–621`.

The abstract, discussion, README and Lean summaries omit \(c_e>0\). In particular, Section 7.1 claims strict inflation whenever \(q_d<1\). With the witness outage rates and \(c_e=0\), both rent and minimum clawback are identically zero under informative monitoring, including at \(q_d=3/4\) for false-positive rates 0 and \(1/4\). The test generator always picks positive effort cost. At \(c_e=1/2\) the R1 rents are \(31/12,3,17/4\) at rates \(0,1/4,1/2\). At \(q_d=1\) all three rents equal \(7/4\). At \(P_H=1\) rent is zero.

**Correction.** Add positive effort cost to the summaries and use detection sensitivity consistently. Include the zero-cost and perfect-detection controls. At zero effort cost, the no-clawback floor contract also induces high effort under the stipulated tie rule. Treat shirking in 3.12–3.13 as a hypothetical cost benchmark there, or use positive effort cost for that behavioral interpretation.

### E. Report actual test coverage and remove repeated checks used to meet the minimum

`verify.py:5–15,381–401,457–500,652–701,736–786,1051–1064,1135–1164,1362–1367,1446–1461,1497–1518,1600–1636`, `README.md:46`, `main.tex:894`.

I instrumented the tracker in memory. Each of the 66 keys is genuine and the total counts successful calls. The following observations rule out the stronger release wording.

- All 48 myopic/robust band checks use the lower endpoint or midpoint. None reaches the excluded upper endpoint or either exterior. All 240 rescue cases are at or above the open lower cutoff. All 75 proposer tests have strictly positive gains. The paired trilemma tests have nine post-cutoffs below 1 and three above, none at 1.
- Of 225 checks each for extraction and safe shares, 120 and 89 respectively use shares outside \([0,1]\). Of 135 solvency checks, 67 use correlations outside \([0,1]\). These are valid algebraic probes. They do not support the stated economic-domain coverage.
- The five fixed Pillar I checks run twice unchanged to reach ten calls. The 135 contagion calls use just three distinct inputs. The 75 pool-compression calls use 60 distinct parameter tuples. The scarce-case comment says cost 6, but the inherited configuration costs \(34/5\). It still tests the capacity guard.
- The suite now exercises two-tier dispatch, infeasible demand, five tied optima per marginal-cost grid, remediation gains, split savings, both off-support branches, outage monotonicity, individual witness constraints, the paired trilemma and both binding directions of the unified cap.

**Correction.** Replace duplicate padding with distinct checks or drop the per-declaration minimum. Add the missing boundaries and separate physical from unrestricted algebraic probes. Alternatively describe the current scope as selected rational assertions mapped to every declaration, including repeated inputs. Refresh reported counts and the manifest after edits.

## Independent witness arithmetic

Slacks measure the amount above each required threshold. IC is the high-minus-low utility difference. LL is \(w-\tau-c_0\). Clawback is positive in every row.

| PDF | System cost | Price schedule | I | IC | LL | III | IV |
|---|---:|---:|---:|---:|---:|---:|---:|
| 6.7 | 38/5 | 4 | 4 | 1/10 | 1/10 | 40 | 2 |
| 6.8 | 73/10 | 4 | −5 | 0 | 0 | 28 | 7/2 |
| 6.9 | 13/2 | 4 | 15 | −1/10 | 1/2 | 40 | 15/2 |
| 6.10 | 67/10 | 21/2 | 3 | 0 | 0 | −35 | 13/2 |
| 6.11 | 38/5 | 4 | 4 | 0 | 0 | 40 | −3 |
| 6.12 | 34/5 | 34/5 | 0 | 0 | 0 | 0 | 0 |

## Independent release checks

All commands ran under the supplied environment and lowered CPU priority. No GPU work or typesetting was performed. The only persistent review output is this report.

| Check | Result |
|---|---|
| `lake build` | Lean 4.33.1, exit 0, 3,017 jobs, zero warnings or errors. All six source files also re-elaborated individually via stdin with no diagnostics. |
| `python3 audit.py` | Exit 0, 100% pass, zero forbidden tokens in executable Lean source. Used a read-only bind of the inputs and an in-memory workspace for log output. Generated and original log SHA-256 both equal `64bf625d5071b404d6a234243dd03bdf3a7022cbc55fe3ee333b4a55efabed69`. |
| Independent Lean checks | Fresh axiom queries for 64 theorems and 2 lemmas each returned exactly `propext`, `Classical.choice`, `Quot.sound`. A separate stdin run passed 29 supplementary examples including the general ceiling identity. |
| `python3 verify.py` | Exit 0, zero failures. Module totals 3,691, 2,500, 2,175, 2,965 and 339. Total 11,670 calls, minimum 10 per identifier. Separate exact calculations reproduced the witness table, Boolean family and counterexamples. |
| Traceability | 66/66 case-sensitive matches by declaration kind, module, label and identifier across Lean, TeX headings and appendix. Each identifier appeared in the corresponding PDF heading and appendix row. Python keys and executed module assignments matched. Printed ranges are 2.1–2.14, 3.1–3.13, 4.1–4.12, 5.1–5.14 and 6.1–6.13. |
| PDF and logs | 24 pages. Zero overfull horizontal or vertical boxes, undefined references or citations, literal double question marks or specified internal leak matches. Twelve underfull horizontal boxes fall outside the stated gate. The specified leak scan also passed across the manifest inputs and typesetting log. |
| Integrity | `sha256sum -c SHA256SUMS.txt` passed 16/16. The file inventory matched exactly after excluding the manifest itself and the requested build tree, caches, environment, logs and reviews. |

**Editorial note.** The local theorem numbers in `MarginFloorCompetition.lean:722,749,783,818` repeat 4.10 and 4.12. Within that local scheme the latter member of each pair should read 4.11 and 4.13 respectively. The printed cross-references and unique Lean symbols are correct.
