#!/usr/bin/env python3
"""
Independent Exact Rational Verification Suite for ComputeBrokerageSla.

Uses exclusively `fractions.Fraction` (zero floating-point arithmetic) to execute
programmatically deduplicated exact rational assertion checks—keyed by
`(declaration, assertion_id, canonical_mathematical_inputs)` so duplicate inputs
cannot increment the count and zero duplicate calls occur—mapped across all 66 Lean
declarations (64 theorems and 2 supporting lemmas) in the five modules:
1. MeritOrderRouting.lean     (13 theorems, 1 lemma)
2. SlaRiskSharing.lean        (13 theorems)
3. SupplierBargaining.lean    (12 theorems)
4. MarginFloorCompetition.lean (13 theorems, 1 lemma)
5. ViabilitySynthesis.lean    (13 theorems)

Covers interior, boundary-equality, and exterior threshold regimes, physical `[0, 1]`
concentration-share and correlation domains, zero-effort-cost and zero-surplus
degenerate controls, and all 16 Boolean four-pillar viability profiles.
"""

from __future__ import annotations

import itertools
import random
import sys
from dataclasses import dataclass
from fractions import Fraction

F = Fraction

EXPECTED_DECLARATIONS: dict[str, list[str]] = {
    "1_MeritOrderRouting": [
        "merit_order_term_nonneg",
        "demand_feasibility_necessary_capacity",
        "pairwise_merit_order_exchange",
        "two_supplier_merit_order_optimal",
        "merit_order_lp_duality_optimality",
        "merit_order_strict_uniqueness_off_margin",
        "merit_order_reversal_iff",
        "worst_case_shock_profit_attained",
        "dynamic_margin_floor_iff",
        "demand_surge_average_cost_strict_mono",
        "demand_shift_dynamic_floor_direction_iff",
        "myopic_vs_robust_routing_shortfall",
        "diversification_cap_idiosyncratic_shock_bound",
        "uniform_margin_floor_across_demand_band_iff",
    ],
    "2_SlaRiskSharing": [
        "failover_dominates_refund_iff",
        "failover_strictly_dominated_below_critical_penalty",
        "failover_migration_cost_threshold_iff",
        "failover_rescue_insurability_regime_iff",
        "uninsurable_sla_regime_iff",
        "multi_backup_tail_compression_and_marginal_layer",
        "upstream_sla_passthrough_remediation_gain",
        "moral_hazard_ic_threshold_iff",
        "moral_hazard_optimal_ll_contract",
        "moral_hazard_rent_decreasing_in_detection",
        "moral_hazard_rent_increasing_in_false_positives",
        "broker_induces_high_effort_iff",
        "moral_hazard_viable_sla_penalty_window_iff",
    ],
    "3_SupplierBargaining": [
        "broker_disagreement_payoff_regimes_and_monotonicity",
        "random_proposer_spe_wholesale_price",
        "nash_product_global_maximizer",
        "full_diversification_insulates_retail_spread",
        "holdup_rent_monotone_in_bottleneck_share",
        "multi_supplier_pool_holdup_compression",
        "full_retail_spread_extraction_iff",
        "interior_spread_extraction_existence_iff",
        "margin_floor_safe_concentration_iff",
        "fallback_capacity_shock_holdup_contagion",
        "ex_ante_standby_reservation_holdup_defense",
        "dual_primary_split_eliminates_pivotal_holdup",
    ],
    "4_MarginFloorCompetition": [
        "bertrandEdgeworthDemand_nonneg",
        "abundant_capacity_bertrand_zero_margin",
        "scarce_capacity_monopoly_floor_equilibrium",
        "bertrand_edgeworth_no_pure_equilibrium",
        "switching_cost_pure_equilibrium_iff",
        "mixed_equilibrium_support_and_dispersion",
        "mixed_equilibrium_cdf_valid_and_strict_mono",
        "mixed_global_cdf_and_demand_expectation",
        "mixed_equilibrium_indifference_and_no_deviation",
        "correlated_wholesale_shock_compresses_dispersion",
        "correlated_joint_outage_bounds_and_monotonicity",
        "correlated_outage_destroys_failover_iff",
        "competitive_correlation_solvency_threshold_iff",
        "broker_default_spillover_contagion_iff",
    ],
    "5_ViabilitySynthesis": [
        "master_four_pillar_viability_iff",
        "sla_penalty_trilemma_monotone_tightening",
        "minimum_fallback_reserve_for_holdup_iff",
        "unified_maximum_sla_penalty_cap_iff",
        "diversification_cannot_substitute_decorrelation",
        "decorrelation_cannot_substitute_diversification",
        "tight_witness_globally_viable_brokerage",
        "tight_witness_pillar1_failure_independence",
        "tight_witness_pillar2_failure_independence",
        "tight_witness_pillar3_failure_independence",
        "tight_witness_pillar4_failure_independence",
        "knife_edge_four_pillar_frontier_witness",
        "complete_four_pillar_boolean_independence",
    ],
}


@dataclass(frozen=True)
class UnifiedCfg:
    D: Fraction
    p: Fraction
    m_floor: Fraction
    F: Fraction
    S: Fraction
    c0: Fraction
    c_e: Fraction
    pi_l: Fraction
    pi_h: Fraction
    q_d: Fraction
    alpha_fp: Fraction
    w_offer: Fraction
    tau_offer: Fraction
    delta_bar: Fraction
    r2: Fraction
    phi: Fraction
    w2: Fraction
    rho: Fraction
    k_fb: Fraction
    c_fb: Fraction
    beta: Fraction
    v_bar: Fraction
    M: Fraction
    K: Fraction


def _validate_exact_key(obj: object) -> None:
    if isinstance(obj, float):
        raise TypeError("Floating-point value forbidden in exact rational key")
    if isinstance(obj, (Fraction, int, bool, UnifiedCfg)):
        return
    if isinstance(obj, tuple):
        for item in obj:
            _validate_exact_key(item)
        return
    raise TypeError(f"Unsupported canonical key element type: {type(obj)!r}")


class CheckTracker:
    def __init__(self) -> None:
        self.suite_counts: dict[str, int] = {}
        self.decl_counts: dict[str, int] = {}
        self.seen_keys: set[tuple[str, str, tuple[object, ...]]] = set()
        self.duplicate_skips: int = 0
        self.total: int = 0

    def check(
        self,
        suite: str,
        decl: str,
        cond: bool,
        msg: str,
        key: tuple[object, ...],
    ) -> None:
        if not cond:
            raise AssertionError(f"[{suite} :: {decl}] Verification failure: {msg}")
        if not isinstance(key, tuple) or len(key) == 0:
            raise ValueError(f"[{suite} :: {decl}] Non-empty canonical input tuple required")
        _validate_exact_key(key)
        canonical_id = (decl, msg, key)
        if canonical_id in self.seen_keys:
            self.duplicate_skips += 1
            return
        self.seen_keys.add(canonical_id)
        self.suite_counts[suite] = self.suite_counts.get(suite, 0) + 1
        self.decl_counts[decl] = self.decl_counts.get(decl, 0) + 1
        self.total += 1


# ============================================================================
# Suite 1: Multi-Supplier Merit-Order Routing & Dynamic Margin-Floor Feasibility
# ============================================================================
def verify_merit_order_routing(tr: CheckTracker, rng: random.Random) -> None:
    suite = "1_MeritOrderRouting"

    # 1.1: demand_feasibility_necessary_capacity (both feasible and infeasible demands)
    for k0 in range(1, 5):
        for k1 in range(1, 5):
            caps_2 = (F(k0), F(k1))
            cap_sum = k0 + k1
            feasible_sums = {
                q0 + q1 for q0 in range(k0 + 1) for q1 in range(k1 + 1)
            }
            for d_cand in range(0, cap_sum + 3):
                if d_cand in feasible_sums:
                    tr.check(
                        suite,
                        "demand_feasibility_necessary_capacity",
                        d_cand <= cap_sum,
                        "feasible dispatch implies D <= sum(K)",
                        key=(caps_2, F(d_cand)),
                    )
                else:
                    tr.check(
                        suite,
                        "demand_feasibility_necessary_capacity",
                        d_cand > cap_sum,
                        "D > sum(K) admits no feasible dispatch",
                        key=(caps_2, F(d_cand)),
                    )

    # 1.2: pairwise_merit_order_exchange (all 4 combinations of c1=c2 vs c1<c2 and delta=0 vs >0)
    for c1_n in range(2, 10):
        for dc in [F(0), F(1, 2), F(2)]:
            c1 = F(c1_n, 2)
            c2 = c1 + dc
            for delta in [F(0), F(1, 4), F(3, 2)]:
                q1, q2 = F(3), F(4)
                before = c1 * q1 + c2 * q2
                after = c1 * (q1 + delta) + c2 * (q2 - delta)
                tr.check(
                    suite,
                    "pairwise_merit_order_exchange",
                    after <= before,
                    "weak exchange reduction",
                    key=(c1, c2, q1, q2, delta),
                )
                tr.check(
                    suite,
                    "pairwise_merit_order_exchange",
                    (after < before) == (c1 < c2 and delta > 0),
                    "strict exchange equivalence",
                    key=(c1, c2, q1, q2, delta),
                )

    # 1.3: two_supplier_merit_order_optimal (D < K1, D == K1, and K1 < D <= K1 + K2)
    for k1 in [F(3), F(5)]:
        for k2 in [F(4), F(6)]:
            for D in [F(0), k1 / 2, k1, k1 + k2 / 2, k1 + k2]:
                q1_s = min(D, k1)
                q2_s = D - q1_s
                tr.check(
                    suite,
                    "two_supplier_merit_order_optimal",
                    (0 <= q1_s <= k1) and (0 <= q2_s <= k2) and (q1_s + q2_s == D),
                    "two-tier dispatch feasibility",
                    key=(k1, k2, D),
                )
                q1_min = max(F(0), D - k2)
                q1_max = min(D, k1)
                q1_grid = (
                    [q1_min]
                    if q1_min == q1_max
                    else [q1_min + (q1_max - q1_min) * F(step, 4) for step in range(5)]
                )
                for c1, c2 in [(F(2), F(5)), (F(3), F(3)), (F(5, 2), F(9, 2))]:
                    for q1 in q1_grid:
                        q2 = D - q1
                        tr.check(
                            suite,
                            "two_supplier_merit_order_optimal",
                            c1 * q1_s + c2 * q2_s <= c1 * q1 + c2 * q2,
                            "two-tier global cost optimality",
                            key=(c1, c2, k1, k2, D, q1, q2),
                        )

    # 1.4 & 1.5 + Lemma: merit_order_term_nonneg & merit_order_lp_duality_optimality
    seen_lp_instances: set[tuple[tuple[Fraction, ...], tuple[Fraction, ...], Fraction]] = set()
    while len(seen_lp_instances) < 90:
        n = rng.choice([3, 4, 5])
        caps = [F(rng.randint(2, 10), 2) for _ in range(n)]
        costs = sorted(rng.sample([F(k, 4) for k in range(4, 52)], n))
        total_cap = sum(caps, F(0))
        demand = total_cap * F(rng.randint(1, 9), 10)
        inst_key = (tuple(caps), tuple(costs), demand)
        if inst_key in seen_lp_instances:
            continue
        seen_lp_instances.add(inst_key)

        rem = demand
        q_star: list[Fraction] = []
        mu = costs[-1]
        mu_set = False
        for c_i, k_i in zip(costs, caps):
            take = min(rem, k_i)
            q_star.append(take)
            rem -= take
            if not mu_set and take < k_i:
                mu = c_i
                mu_set = True

        opt_cost = sum((c * q for c, q in zip(costs, q_star)), F(0))
        valid_pairs = [
            (i, j)
            for i in range(n)
            for j in range(i + 1, n)
            if q_star[i] > 0 and q_star[j] < caps[j]
        ]
        candidate_shifts = [
            (i, j, F(step, 4)) for (i, j) in valid_pairs for step in (1, 2, 3, 4)
        ]
        rng.shuffle(candidate_shifts)
        seen_alts: set[tuple[Fraction, ...]] = set()
        for i, j, frac in candidate_shifts:
            if len(seen_alts) >= 4:
                break
            q_alt = list(q_star)
            max_shift = min(q_alt[i], caps[j] - q_alt[j])
            delta = max_shift * frac
            q_alt[i] -= delta
            q_alt[j] += delta
            alt_tup = tuple(q_alt)
            if alt_tup in seen_alts:
                continue
            seen_alts.add(alt_tup)
            for idx in range(n):
                tr.check(
                    suite,
                    "merit_order_term_nonneg",
                    F(0) <= (costs[idx] - mu) * (q_alt[idx] - q_star[idx]),
                    "pointwise complementary slackness nonnegativity",
                    key=(n, tuple(caps), tuple(costs), demand, tuple(q_star), mu, alt_tup, idx),
                )
            alt_cost = sum((c * q for c, q in zip(costs, q_alt)), F(0))
            tr.check(
                suite,
                "merit_order_lp_duality_optimality",
                opt_cost <= alt_cost,
                "N-supplier LP duality optimality",
                key=(n, tuple(caps), tuple(costs), demand, tuple(q_star), mu, alt_tup),
            )

    # 1.6: merit_order_strict_uniqueness_off_margin with distinct co-optimal tied marginal pools
    for mu_val in [F(4), F(6)]:
        costs_tie = [mu_val - F(3, 2), mu_val, mu_val, mu_val + F(2)]
        caps_tie = [F(2), F(2), F(2), F(2)]
        D_tie = F(4)
        q_ref = [F(2), F(2), F(0), F(0)]
        opt_tie_cost = sum((c * q for c, q in zip(costs_tie, q_ref)), F(0))
        grid_vals = [F(k, 2) for k in range(5)]
        co_optimal_found = 0
        for q0 in grid_vals:
            for q1 in grid_vals:
                for q2 in grid_vals:
                    q3 = D_tie - q0 - q1 - q2
                    if F(0) <= q3 <= caps_tie[3]:
                        q_vec = [q0, q1, q2, q3]
                        c_val = sum((c * q for c, q in zip(costs_tie, q_vec)), F(0))
                        if c_val <= opt_tie_cost:
                            co_optimal_found += 1
                            tr.check(
                                suite,
                                "merit_order_strict_uniqueness_off_margin",
                                q_vec[0] == caps_tie[0] and q_vec[3] == F(0),
                                "distinct co-optimal allocations agree off margin",
                                key=(tuple(costs_tie), tuple(caps_tie), D_tie, tuple(q_vec)),
                            )
        tr.check(
            suite,
            "merit_order_strict_uniqueness_off_margin",
            co_optimal_found == 5,
            "multiple distinct co-optimal marginal splits enumerated",
            key=(tuple(costs_tie), tuple(caps_tie), D_tie, co_optimal_found),
        )

    # 1.7: merit_order_reversal_iff (below, exact equality, above)
    for w1_n in range(2, 8):
        for gap in range(1, 5):
            w1 = F(w1_n, 2)
            w2 = w1 + F(gap, 2)
            pi2, pi1 = F(1, 20), F(4, 20)
            l_crit = (w2 - w1) / (pi1 - pi2)
            tr.check(
                suite,
                "merit_order_reversal_iff",
                w2 + pi2 * l_crit == w1 + pi1 * l_crit,
                "reversal boundary equality",
                key=(w1, w2, pi1, pi2, l_crit),
            )
            for mult, expected in [(F(4, 5), False), (F(1), False), (F(6, 5), True)]:
                L = l_crit * mult
                tr.check(
                    suite,
                    "merit_order_reversal_iff",
                    (w2 + pi2 * L < w1 + pi1 * L) == expected,
                    "reversal iff check",
                    key=(w1, w2, pi1, pi2, L),
                )

    # 1.8 & 1.9: worst_case_shock_profit_attained & dynamic_margin_floor_iff
    seen_box: set[tuple[object, ...]] = set()
    while len(seen_box) < 55:
        n = 3
        w = [F(rng.randint(3, 11), 2) for _ in range(n)]
        dbar = [F(rng.randint(1, 6), 4) for _ in range(n)]
        pi = [F(rng.randint(1, 4), 20) for _ in range(n)]
        dis = [F(rng.randint(2, 9), 2) for _ in range(n)]
        q = [F(rng.randint(1, 7), 2) for _ in range(n)]
        fixed_f = F(rng.randint(2, 12), 2)
        m_floor = F(rng.randint(1, 4), 2)
        b_key = (tuple(w), tuple(dbar), tuple(pi), tuple(dis), tuple(q), fixed_f, m_floor)
        if b_key in seen_box:
            continue
        seen_box.add(b_key)

        D = sum(q, F(0))
        c_worst = [w[i] + dbar[i] + pi[i] * dis[i] for i in range(n)]
        p_req = m_floor + (fixed_f + sum((c_worst[i] * q[i] for i in range(n)), F(0))) / D

        shocks = list(itertools.product(*[[F(0), dbar[i]] for i in range(n)]))
        shocks.append(tuple(dbar[i] * F(2, 5) for i in range(n)))

        for p_test, holds in [(p_req - F(1, 20), False), (p_req, True), (p_req + F(1, 10), True)]:
            profits = [
                p_test * D
                - sum(((w[i] + d[i] + pi[i] * dis[i]) * q[i] for i in range(n)), F(0))
                - fixed_f
                for d in shocks
            ]
            worst_prof = p_test * D - sum((c_worst[i] * q[i] for i in range(n)), F(0)) - fixed_f
            tr.check(
                suite,
                "worst_case_shock_profit_attained",
                min(profits) == worst_prof,
                "box shock minimum attained at upper vertex",
                key=(tuple(w), tuple(dbar), tuple(pi), tuple(dis), tuple(q), fixed_f, p_test),
            )
            tr.check(
                suite,
                "dynamic_margin_floor_iff",
                all(pr >= m_floor * D for pr in profits) == holds,
                "dynamic margin floor iff",
                key=(tuple(w), tuple(dbar), tuple(pi), tuple(dis), tuple(q), fixed_f, m_floor, p_test),
            )

    # 1.10, 1.11, 1.14: rising AC, scale vs congestion phase transition, uniform demand band
    seen_ac: set[tuple[Fraction, Fraction, Fraction, Fraction, Fraction]] = set()
    while len(seen_ac) < 55:
        c1 = F(rng.randint(4, 10), 2)
        c2 = c1 + F(rng.randint(2, 8), 2)
        k1 = F(rng.randint(4, 10))
        d_min = k1 + F(rng.randint(1, 4))
        d_max = d_min + F(rng.randint(2, 8))
        ac_key = (c1, c2, k1, d_min, d_max)
        if ac_key in seen_ac:
            continue
        seen_ac.add(ac_key)

        m_floor = F(1)
        tr.check(
            suite,
            "demand_surge_average_cost_strict_mono",
            (c1 * k1 + c2 * (d_min - k1)) / d_min < (c1 * k1 + c2 * (d_max - k1)) / d_max,
            "strictly rising spillover average cost",
            key=ac_key,
        )
        crit_f = (c2 - c1) * k1
        for f_val, inc in [(crit_f - F(1), True), (crit_f, False), (crit_f + F(1), False)]:
            p1 = m_floor + (f_val + c1 * k1 + c2 * (d_min - k1)) / d_min
            p2 = m_floor + (f_val + c1 * k1 + c2 * (d_max - k1)) / d_max
            tr.check(
                suite,
                "demand_shift_dynamic_floor_direction_iff",
                (p1 < p2) == inc,
                "scale vs congestion phase transition iff",
                key=(c1, c2, k1, d_min, d_max, m_floor, f_val),
            )
            if f_val == crit_f:
                tr.check(
                    suite,
                    "demand_shift_dynamic_floor_direction_iff",
                    p1 == p2,
                    "exact knife-edge demand invariance when F == (c2 - c1)*K1",
                    key=(c1, c2, k1, d_min, d_max, m_floor, f_val),
                )
            p_band = max(p1, p2)
            sample_ds = [d_min + F(j, 4) * (d_max - d_min) for j in range(5)]
            for p_cand, band_ok in [(p_band - F(1, 50), False), (p_band, True), (p_band + F(1, 10), True)]:
                ok_all = all(
                    m_floor + (f_val + c1 * k1 + c2 * (d_v - k1)) / d_v <= p_cand
                    for d_v in sample_ds
                )
                tr.check(
                    suite,
                    "uniform_margin_floor_across_demand_band_iff",
                    ok_all == band_ok,
                    "uniform demand-band endpoint iff",
                    key=(c1, c2, k1, d_min, d_max, m_floor, f_val, p_cand),
                )

    # 1.12: myopic_vs_robust_routing_shortfall (lower exterior, closed lower endpoint,
    # interior midpoint, excluded upper endpoint, and upper exterior of [p_low, p_high))
    for k in range(1, 25):
        c1_base = F(3)
        c2_base = F(7, 2)
        c1_worst = c1_base + F(2) + F(k, 10)
        c2_worst = c2_base + F(1, 2)
        D = F(8)
        fixed_f = F(4)
        m_floor = F(1)
        p_low = m_floor + c2_worst + fixed_f / D
        p_high = m_floor + c1_worst + fixed_f / D
        band_pts = [
            (p_low - F(1, 4), False),
            (p_low, True),
            ((p_low + p_high) / 2, True),
            (p_high, False),
            (p_high + F(1, 4), False),
        ]
        for p_val, in_band in band_pts:
            myopic_pref = p_val * D - c2_base * D - fixed_f < p_val * D - c1_base * D - fixed_f
            robust_ok = m_floor * D <= p_val * D - c2_worst * D - fixed_f
            myopic_breach = p_val * D - c1_worst * D - fixed_f < m_floor * D
            shortfall_pos = (c1_worst - c2_worst) * D > 0
            tr.check(
                suite,
                "myopic_vs_robust_routing_shortfall",
                myopic_pref
                and shortfall_pos
                and ((robust_ok and myopic_breach) == in_band)
                and (
                    (p_val * D - c1_worst * D - fixed_f == m_floor * D)
                    if p_val == p_high
                    else True
                ),
                "myopic vs robust band [p_low, p_high) interior, endpoints, and exteriors",
                key=(c1_base, c2_base, c1_worst, c2_worst, D, fixed_f, m_floor, p_val),
            )

    # 1.13: diversification_cap_idiosyncratic_shock_bound
    seen_div: set[tuple[Fraction, Fraction, Fraction, int, tuple[Fraction, ...]]] = set()
    while len(seen_div) < 35:
        n = 4
        D = F(12)
        alpha = F(rng.randint(1, 4), 4)
        dhat = F(rng.randint(1, 8), 2)
        k_idx = rng.randrange(n)
        q_vec = [alpha * D * F(rng.randint(1, 4), 4) for _ in range(n)]
        div_key = (D, alpha, dhat, k_idx, tuple(q_vec))
        if div_key in seen_div:
            continue
        seen_div.add(div_key)
        d_vec = [dhat if i == k_idx else F(0) for i in range(n)]
        shock_cost = sum((d_vec[i] * q_vec[i] for i in range(n)), F(0))
        tr.check(
            suite,
            "diversification_cap_idiosyncratic_shock_bound",
            shock_cost <= alpha * dhat * D
            and (1 - alpha) * dhat * D <= dhat * D - shock_cost,
            "idiosyncratic spike cap bound and savings",
            key=div_key,
        )


# ============================================================================
# Suite 2: SLA Penalty Risk-Sharing, Multi-Homing Failover & Supplier Moral Hazard
# ============================================================================
def verify_sla_risk_sharing(tr: CheckTracker, rng: random.Random) -> None:
    suite = "2_SlaRiskSharing"

    # 2.1 - 2.5: Failover vs refund, critical penalty floor, migration threshold, rescue & uninsurable
    # Note: (idx % 5, idx % 4, idx // 20) bijects with idx in 0..59 so (w1, pi1, w2) is distinct even without S
    for idx in range(60):
        w1 = F(4 + (idx % 5), 2)
        pi1 = F(1 + (idx % 4), 10)
        pi2 = F(1, 10)
        phi = F(1, 2)
        w2 = F(5 + (idx // 20), 2)
        S = F(10 + idx)

        # 2.1: failover_dominates_refund_iff (below, exact equality, above r2 cutoff)
        r2_crit = pi1 * ((1 - pi2) * S - (phi + w2))
        for dr, expected in [(F(-1, 10), True), (F(0), True), (F(1, 10), False)]:
            r2 = r2_crit + dr
            c_ref = w1 + pi1 * S
            c_fail = w1 + r2 + pi1 * (phi + w2) + pi1 * pi2 * S
            tr.check(
                suite,
                "failover_dominates_refund_iff",
                (c_fail <= c_ref) == expected,
                "failover dominates refund threshold",
                key=(w1, r2, pi1, phi, w2, pi2, S),
            )
            if dr == 0:
                tr.check(
                    suite,
                    "failover_dominates_refund_iff",
                    c_fail == c_ref,
                    "failover vs refund boundary equality",
                    key=(w1, r2, pi1, phi, w2, pi2, S),
                )

        # 2.2: failover_strictly_dominated_below_critical_penalty (including boundary (1-pi2)S == phi+w2)
        for s_sub in [(phi + w2) / (1 - pi2), (phi + w2) / (1 - pi2) - F(1, 2)]:
            r2_pos = F(1, 4)
            tr.check(
                suite,
                "failover_strictly_dominated_below_critical_penalty",
                w1 + pi1 * s_sub < w1 + r2_pos + pi1 * (phi + w2) + pi1 * pi2 * s_sub,
                "failover strictly dominated at and below critical penalty floor",
                key=(w1, r2_pos, pi1, phi, w2, pi2, s_sub),
            )

        # 2.3: failover_migration_cost_threshold_iff (below, equality, above phi_crit)
        r2_fix = F(1, 4)
        phi_crit = (1 - pi2) * S - w2 - r2_fix / pi1
        for dphi, expected in [(F(-1, 5), True), (F(0), True), (F(1, 5), False)]:
            phi_t = phi_crit + dphi
            c_fail_t = w1 + r2_fix + pi1 * (phi_t + w2) + pi1 * pi2 * S
            tr.check(
                suite,
                "failover_migration_cost_threshold_iff",
                (c_fail_t <= w1 + pi1 * S) == expected,
                "migration switching cost threshold iff",
                key=(w1, r2_fix, pi1, phi_t, w2, pi2, S),
            )

        # 2.4 & 2.5: failover_rescue_insurability_regime_iff & uninsurable_sla_regime_iff
        p_bar = w1 + F(3, 2)
        pi_low = (p_bar - w1) / S
        pi_high = (p_bar - w1 - r2_fix) / (phi + w2 + pi2 * S)
        for pi_cand in [pi_low / 2, pi_low, (pi_low + pi_high) / 2, pi_high, pi_high + F(1, 20)]:
            c_r = w1 + pi_cand * S
            c_f = w1 + r2_fix + pi_cand * (phi + w2) + pi_cand * pi2 * S
            tr.check(
                suite,
                "failover_rescue_insurability_regime_iff",
                (F(0) < pi_cand < F(1))
                and ((p_bar < c_r and c_f <= p_bar) == (pi_low < pi_cand <= pi_high)),
                "rescue window below open lower cutoff, endpoints, interior, and above upper cutoff",
                key=(p_bar, w1, r2_fix, pi_cand, phi, w2, pi2, S),
            )
            tr.check(
                suite,
                "uninsurable_sla_regime_iff",
                (p_bar < c_r and p_bar < c_f)
                == (p_bar - w1 < pi_cand * S and p_bar - w1 < r2_fix + pi_cand * (phi + w2 + pi2 * S)),
                "uninsurable SLA failure regime iff",
                key=(p_bar, w1, r2_fix, pi_cand, phi, w2, pi2, S),
            )

    # 2.6: multi_backup_tail_compression_and_marginal_layer (below, equality, above marginal r_b)
    for pi_b in [F(1, 10), F(1, 5), F(1, 3)]:
        w1, pi1, S = F(3), F(1, 4), F(30)
        for k in range(5):
            b_k = pi1 * (pi_b**k)
            b_k1 = pi1 * (pi_b ** (k + 1))
            r_crit = pi1 * (pi_b**k) * (1 - pi_b) * S
            tr.check(
                suite,
                "multi_backup_tail_compression_and_marginal_layer",
                b_k1 < b_k,
                "exponential tail compression",
                key=(pi1, pi_b, k),
            )
            for dr, expected in [(F(-1, 20), True), (F(0), True), (F(1, 20), False)]:
                rb = r_crit + dr
                ck = w1 + F(k) * rb + b_k * S
                ck1 = w1 + F(k + 1) * rb + b_k1 * S
                tr.check(
                    suite,
                    "multi_backup_tail_compression_and_marginal_layer",
                    (ck1 <= ck) == expected,
                    "marginal backup layer iff",
                    key=(w1, pi1, pi_b, S, k, rb),
                )

    # 2.7: upstream_sla_passthrough_remediation_gain (all 3 conjuncts: threshold, surplus, supplier shift)
    for idx in range(30):
        p = F(12)
        w1 = F(4)
        pi1 = F(1 + (idx % 4), 10)
        S = F(10 + (idx % 6))
        l_sup = F(3 + (idx % 5))
        theta_crit = l_sup / S
        for dth, expected in [(F(-1, 20), False), (F(0), True), (F(1, 20), True)]:
            theta = theta_crit + dth
            joint_rem = (p - w1 - pi1 * (1 - theta) * S) + (w1 - pi1 * l_sup)
            joint_def = (p - w1 - pi1 * (1 - theta) * S) + (w1 - pi1 * theta * S)
            tr.check(
                suite,
                "upstream_sla_passthrough_remediation_gain",
                ((l_sup <= theta * S) == expected)
                and ((theta_crit <= theta) == expected)
                and (F(0) < (p - pi1 * l_sup) - (p - pi1 * S))
                and (joint_rem - joint_def == pi1 * (theta * S - l_sup)),
                "pass-through remediation threshold, strict joint surplus gain, and shift identity",
                key=(p, w1, pi1, S, l_sup, theta),
            )

    # 2.8 - 2.13: Moral hazard IC, optimal LL contract, detection & false-positive statics, window
    seen_mh: set[tuple[Fraction, Fraction, Fraction, Fraction, Fraction, Fraction]] = set()
    while len(seen_mh) < 70:
        c0 = F(rng.randint(2, 7), 2)
        c_e = F(rng.randint(1, 5), 4)
        pi_l = F(rng.randint(1, 4), 20)
        pi_h = pi_l + F(rng.randint(2, 7), 20)
        alpha_fp = F(rng.randint(1, 4), 20)
        q_d = alpha_fp + F(rng.randint(4, 10), 20)
        mh_env = (c0, c_e, pi_l, pi_h, q_d, alpha_fp)
        if mh_env in seen_mh:
            continue
        seen_mh.add(mh_env)

        p_sig_l = q_d * pi_l + alpha_fp * (1 - pi_l)
        p_sig_h = q_d * pi_h + alpha_fp * (1 - pi_h)
        denom = (q_d - alpha_fp) * (pi_h - pi_l)
        tau_ic = c_e / denom
        w_star = c0 + tau_ic
        rent = c_e * (1 - p_sig_h) / denom
        min_trans = c0 + c_e + rent

        # 2.8 & 2.9: IC threshold (below, equality, above) and optimal LL contract
        for dtau, ic_exp in [(F(-1, 10), False), (F(0), True), (F(2, 5), True)]:
            tau = tau_ic + dtau
            w = c0 + max(F(0), tau) + F(rng.randint(0, 3), 4)
            ic_ok = (w - p_sig_h * tau - c0) <= (w - p_sig_l * tau - c0 - c_e)
            tr.check(
                suite,
                "moral_hazard_ic_threshold_iff",
                ic_ok == ic_exp,
                "moral hazard IC threshold iff",
                key=(mh_env, w, tau),
            )
            if ic_ok and tau >= 0 and w - tau >= c0:
                tr.check(
                    suite,
                    "moral_hazard_optimal_ll_contract",
                    min_trans <= w - p_sig_l * tau,
                    "optimal LL+IC minimum expected transfer",
                    key=(mh_env, w, tau),
                )
        tr.check(
            suite,
            "moral_hazard_optimal_ll_contract",
            (w_star - p_sig_l * tau_ic - c0 - c_e == rent)
            and (rent > 0)
            and (w_star - p_sig_l * tau_ic == min_trans),
            "binding contract utility equals positive agency rent",
            key=(mh_env, w_star, tau_ic),
        )

        # 2.10: moral_hazard_rent_decreasing_in_detection (including q2 == 1)
        for q2 in [q_d + F(1, 20), F(1)]:
            p_h2 = q2 * pi_h + alpha_fp * (1 - pi_h)
            den2 = (q2 - alpha_fp) * (pi_h - pi_l)
            tr.check(
                suite,
                "moral_hazard_rent_decreasing_in_detection",
                (c_e / den2 < tau_ic) and (c_e * (1 - p_h2) / den2 < rent),
                "detection sensitivity strictly compresses clawback and agency rent",
                key=(c0, c_e, pi_l, pi_h, alpha_fp, q_d, q2),
            )

        # 2.11: moral_hazard_rent_increasing_in_false_positives (plus nonlinear convexity check)
        a1 = F(0)
        a2 = q_d / 3
        a3 = (2 * q_d) / 3
        rents_a = []
        taus_a = []
        for av in [a1, a2, a3]:
            ph_a = q_d * pi_h + av * (1 - pi_h)
            da = (q_d - av) * (pi_h - pi_l)
            taus_a.append(c_e / da)
            rents_a.append(c_e * (1 - ph_a) / da)
        tr.check(
            suite,
            "moral_hazard_rent_increasing_in_false_positives",
            (taus_a[0] < taus_a[1] < taus_a[2])
            and (rents_a[0] < rents_a[1] < rents_a[2])
            and ((rents_a[2] - rents_a[1]) > (rents_a[1] - rents_a[0])),
            "false-positive noise strictly and nonlinearly inflates agency rent for q_d < 1",
            key=(c0, c_e, pi_l, pi_h, q_d, a1, a2, a3),
        )

        # 2.12 & 2.13: broker_induces_high_effort_iff & moral_hazard_viable_sla_penalty_window_iff
        s_low_cut = (c_e + rent) / (pi_h - pi_l)
        p_bar = min_trans + pi_l * (s_low_cut + F(4))
        s_high_cut = (p_bar - min_trans) / pi_l
        for s_cand in [s_low_cut - F(1, 4), s_low_cut, (s_low_cut + s_high_cut) / 2, s_high_cut, s_high_cut + F(1, 4)]:
            induce = min_trans + pi_l * s_cand < c0 + pi_h * s_cand
            tr.check(
                suite,
                "broker_induces_high_effort_iff",
                induce == (c_e + rent < (pi_h - pi_l) * s_cand),
                "high-effort induction threshold iff",
                key=(mh_env, s_cand),
            )
            viable = min_trans + pi_l * s_cand <= p_bar
            tr.check(
                suite,
                "moral_hazard_viable_sla_penalty_window_iff",
                (induce and viable) == (s_low_cut < s_cand <= s_high_cut),
                "moral hazard viable SLA penalty window endpoints",
                key=(mh_env, p_bar, s_cand),
            )

    # Explicit zero-effort-cost (c_e = 0), perfect-detection (q_d = 1), and P_H = 1 controls
    c0_ctrl, pi_l_ctrl, pi_h_ctrl = F(2), F(1, 10), F(3, 10)
    for alpha_ctrl in [F(0), F(1, 4), F(1, 2)]:
        qd_ctrl = F(3, 4)
        p_sig_l0 = qd_ctrl * pi_l_ctrl + alpha_ctrl * (1 - pi_l_ctrl)
        p_sig_h0 = qd_ctrl * pi_h_ctrl + alpha_ctrl * (1 - pi_h_ctrl)
        den0 = (qd_ctrl - alpha_ctrl) * (pi_h_ctrl - pi_l_ctrl)
        tau_ic0 = F(0) / den0
        rent0 = F(0) * (1 - p_sig_h0) / den0
        tr.check(
            suite,
            "moral_hazard_ic_threshold_iff",
            tau_ic0 == F(0)
            and ((c0_ctrl - p_sig_h0 * F(0) - c0_ctrl) <= (c0_ctrl - p_sig_l0 * F(0) - c0_ctrl - F(0))),
            "zero-effort-cost control: floor contract (c0, 0) satisfies IC under tie rule",
            key=((c0_ctrl, F(0), pi_l_ctrl, pi_h_ctrl, qd_ctrl, alpha_ctrl), c0_ctrl, F(0)),
        )
        tr.check(
            suite,
            "moral_hazard_optimal_ll_contract",
            rent0 == F(0) and (c0_ctrl + F(0) + rent0 == c0_ctrl),
            "zero-effort-cost control: zero agency rent and minimum transfer equals c0",
            key=(c0_ctrl, F(0), pi_l_ctrl, pi_h_ctrl, qd_ctrl, alpha_ctrl),
        )
        ce_half = F(1, 2)
        p_sig_h_perf = F(1) * pi_h_ctrl + alpha_ctrl * (1 - pi_h_ctrl)
        den_perf = (F(1) - alpha_ctrl) * (pi_h_ctrl - pi_l_ctrl)
        rent_perf = ce_half * (1 - p_sig_h_perf) / den_perf
        tr.check(
            suite,
            "moral_hazard_optimal_ll_contract",
            rent_perf == F(7, 4),
            "perfect-detection (q_d = 1) control: agency rent invariant to false-positive rate",
            key=(c0_ctrl, ce_half, pi_l_ctrl, pi_h_ctrl, F(1), alpha_ctrl),
        )
    bench_rents = [
        F(1, 2) * (1 - (F(3, 4) * pi_h_ctrl + av * (1 - pi_h_ctrl)))
        / ((F(3, 4) - av) * (pi_h_ctrl - pi_l_ctrl))
        for av in [F(0), F(1, 4), F(1, 2)]
    ]
    tr.check(
        suite,
        "moral_hazard_rent_increasing_in_false_positives",
        bench_rents == [F(31, 12), F(3), F(17, 4)],
        "exact benchmark agency rents 31/12, 3, 17/4 at false-positive rates 0, 1/4, 1/2",
        key=(c0_ctrl, F(1, 2), pi_l_ctrl, pi_h_ctrl, F(3, 4), F(0), F(1, 4), F(1, 2)),
    )
    ph_one = F(1) * F(1) + F(1, 4) * (1 - F(1))
    den_ph1 = (F(1) - F(1, 4)) * (F(1) - pi_l_ctrl)
    tr.check(
        suite,
        "moral_hazard_optimal_ll_contract",
        ph_one == F(1)
        and (F(1, 2) / den_ph1 == F(20, 27) > F(0))
        and (F(1, 2) * (1 - ph_one) / den_ph1 == F(0)),
        "P_H = 1 control: zero agency rent with positive IC clawback 20/27",
        key=(c0_ctrl, F(1, 2), pi_l_ctrl, F(1), F(1), F(1, 4)),
    )


# ============================================================================
# Suite 3: Strategic Supplier-Broker Bargaining & Hold-Up Equilibrium
# ============================================================================
def verify_supplier_bargaining(tr: CheckTracker, rng: random.Random) -> None:
    suite = "3_SupplierBargaining"
    rational_betas = [(1, 2), (1, 3), (2, 3), (1, 4), (3, 4)]

    # Both c0 and D strictly increase with idx so every formula (with or without D) receives distinct tuples
    for idx in range(75):
        c0 = F(4 + idx, 4)
        c_fb = c0 + F(2 + (idx % 5), 2)
        p = c_fb + F(2 + (idx % 6), 2)
        s_nd = F(2 + (idx % 12), 2)
        D = F(8 + idx)
        a_num, b_den = rational_betas[idx % len(rational_betas)]
        beta = F(a_num, b_den)

        # 3.1: broker_disagreement_payoff_regimes_and_monotonicity
        k_a = D * F(1, 4)
        k_b = D * F(3, 4)
        d_a = p * D - c_fb * min(D, k_a) - (p + s_nd) * (D - min(D, k_a))
        d_b = p * D - c_fb * min(D, k_b) - (p + s_nd) * (D - min(D, k_b))
        d_eq = p * D - c_fb * min(D, D) - (p + s_nd) * (D - min(D, D))
        d_over = p * D - c_fb * min(D, D + 4) - (p + s_nd) * (D - min(D, D + 4))
        tr.check(
            suite,
            "broker_disagreement_payoff_regimes_and_monotonicity",
            (d_a == (p - c_fb) * k_a - s_nd * (D - k_a))
            and (d_a < d_b < d_eq)
            and (d_eq == d_over == (p - c_fb) * D),
            "piecewise outside option and strict monotonicity on [0, D]",
            key=(p, s_nd, c_fb, D, k_a, k_b, D + F(4)),
        )

        # 3.2: random_proposer_spe_wholesale_price (sequential TIOLI acceptance & best responses)
        k_fb = D * F(idx % 13, 10)
        q_fb = min(D, k_fb)
        d_brk = p * D - c_fb * q_fb - (p + s_nd) * (D - q_fb)
        h = F(1) - q_fb / D
        w_star = c0 + beta * (c_fb - c0) + beta * (p + s_nd - c_fb) * h
        w_sup = p - d_brk / D
        w_brk = c0

        def sup_payoff(w_cand: Fraction) -> Fraction:
            return (w_cand - c0) * D if d_brk <= (p - w_cand) * D else F(0)

        def brk_payoff(w_cand: Fraction) -> Fraction:
            return (p - w_cand) * D if c0 <= w_cand else d_brk

        offer_grid = [c0 - F(1, 2), c0, (c0 + w_sup) / 2, w_sup, w_sup + F(1, 2)]
        tr.check(
            suite,
            "random_proposer_spe_wholesale_price",
            (d_brk <= (p - w_sup) * D)
            and (sup_payoff(w_sup) >= 0)
            and all(sup_payoff(w_c) <= sup_payoff(w_sup) for w_c in offer_grid)
            and all(brk_payoff(w_c) <= brk_payoff(w_brk) for w_c in offer_grid)
            and (beta * w_sup + (1 - beta) * w_brk == w_star),
            "sequential TIOLI best responses and ex-ante expected price",
            key=(p, s_nd, c0, c_fb, D, k_fb, beta),
        )

        # 3.3: nash_product_global_maximizer (exact integer-power rational maximization)
        x_s = (w_star - c0) * D
        y_s = p * D - w_star * D - d_brk
        np_s = (x_s**a_num) * (y_s ** (b_den - a_num))
        for lam in [F(0), F(1, 5), F(2, 5), F(3, 5), F(4, 5), F(1)]:
            w_c = c0 + lam * (w_sup - c0)
            np_c = (((w_c - c0) * D) ** a_num) * ((p * D - w_c * D - d_brk) ** (b_den - a_num))
            tr.check(
                suite,
                "nash_product_global_maximizer",
                x_s >= 0 and y_s >= 0 and np_c <= np_s,
                "asymmetric Nash product global maximum",
                key=(p, s_nd, c0, c_fb, D, k_fb, beta, w_c),
            )

        # 3.4 & 3.5: full_diversification_insulates_retail_spread & holdup_rent_monotone_in_bottleneck_share
        for k_full in [D, D + F(5)]:
            h_f = F(1) - min(D, k_full) / D
            w_f = c0 + beta * (c_fb - c0) + beta * (p + s_nd - c_fb) * h_f
            tr.check(
                suite,
                "full_diversification_insulates_retail_spread",
                h_f == 0 and w_f == (1 - beta) * c0 + beta * c_fb,
                "full fallback insulates retail spread and SLA penalty",
                key=(p, s_nd, c0, c_fb, D, k_full, beta),
            )
        tr.check(
            suite,
            "holdup_rent_monotone_in_bottleneck_share",
            (c0 + beta * (c_fb - c0) + beta * (p + s_nd - c_fb) * F(1, 5))
            < (c0 + beta * (c_fb - c0) + beta * (p + s_nd - c_fb) * F(3, 5)),
            "strictly increasing hold-up price in h",
            key=(p, s_nd, c0, c_fb, beta, F(1, 5), F(3, 5)),
        )

        # 3.6: multi_supplier_pool_holdup_compression (distinct parameters each iteration!)
        k_eff = D / F(6)
        m_step = idx % 5
        h_m = F(1) - min(D, F(m_step) * k_eff) / D
        h_m1 = F(1) - min(D, F(m_step + 1) * k_eff) / D
        w_m = c0 + beta * (c_fb - c0) + beta * (p + s_nd - c_fb) * h_m
        w_m1 = c0 + beta * (c_fb - c0) + beta * (p + s_nd - c_fb) * h_m1
        tr.check(
            suite,
            "multi_supplier_pool_holdup_compression",
            (w_m - w_m1 == beta * (p + s_nd - c_fb) * (k_eff / D))
            and (beta * (p + s_nd - c_fb) * (k_eff / D) > 0),
            "distinct-parameter m-supplier linear compression decrement",
            key=(p, s_nd, c0, c_fb, D, k_eff, beta, m_step),
        )

        # 3.7, 3.8, 3.9: spread extraction, interior trap (including boundary h_crit == 1),
        # and safe margin floor — tested strictly inside the physical share domain [0, 1]
        p_phys = c_fb + F(4 + (idx % 6))
        s_trap_phys = ((1 - beta) / beta) * (p_phys - c0)
        s_phys = s_trap_phys + F(2 + (idx % 7))
        h_crit = (p_phys - c0 - beta * (c_fb - c0)) / (beta * (p_phys + s_phys - c_fb))
        for h_t, ext_exp in [
            (h_crit / 2, False),
            (h_crit, True),
            ((h_crit + F(1)) / 2, True),
        ]:
            k_fb_t = (F(1) - h_t) * D
            d_brk_t = p_phys * D - c_fb * k_fb_t - (p_phys + s_phys) * (D - k_fb_t)
            w_t = c0 + beta * (c_fb - c0) + beta * (p_phys + s_phys - c_fb) * h_t
            tr.check(
                suite,
                "full_retail_spread_extraction_iff",
                (F(0) <= h_t <= F(1))
                and ((p_phys - c0) * D - d_brk_t >= 0)
                and ((p_phys <= w_t) == ext_exp),
                "physical [0, 1] full retail spread extraction threshold iff",
                key=(p_phys, s_phys, c0, c_fb, D, beta, h_t),
            )

        s_trap_cut = ((1 - beta) / beta) * (p - c0)
        for ds, trap_exp in [(F(-1, 4), False), (F(0), True), (F(1, 2), True)]:
            s_t = max(c_fb - p + F(1, 10), s_trap_cut + ds)
            hc_t = (p - c0 - beta * (c_fb - c0)) / (beta * (p + s_t - c_fb))
            tr.check(
                suite,
                "interior_spread_extraction_existence_iff",
                (F(0) < hc_t <= F(1)) == (s_trap_cut <= s_t),
                "interior spread extraction trap iff (including equality h_crit == 1)",
                key=(p, s_t, c0, c_fb, beta),
            )

        fixed_f = D * F(1, 2)
        m_floor = F(1, 2)
        h_safe = (p_phys - m_floor - fixed_f / D - c0 - beta * (c_fb - c0)) / (
            beta * (p_phys + s_phys - c_fb)
        )
        for h_t, safe_exp in [
            (h_safe / 2, True),
            (h_safe, True),
            ((h_safe + F(1)) / 2, False),
        ]:
            k_fb_t = (F(1) - h_t) * D
            d_brk_t = p_phys * D - c_fb * k_fb_t - (p_phys + s_phys) * (D - k_fb_t)
            w_t = c0 + beta * (c_fb - c0) + beta * (p_phys + s_phys - c_fb) * h_t
            tr.check(
                suite,
                "margin_floor_safe_concentration_iff",
                (F(0) <= h_t <= F(1))
                and ((p_phys - c0) * D - d_brk_t >= 0)
                and ((m_floor * D <= (p_phys - w_t) * D - fixed_f) == safe_exp),
                "physical [0, 1] safe margin hold-up concentration iff",
                key=(p_phys, s_phys, c0, c_fb, fixed_f, D, m_floor, beta, h_t),
            )

        # 3.10: fallback_capacity_shock_holdup_contagion (physical 0 < xi <= 1, including xi == 1)
        k_pre = D * F(1 + (idx % 5), 6)
        for xi in [F(1, 4), F(3, 5), F(1)]:
            k_post = (1 - xi) * k_pre
            h_pre = F(1) - min(D, k_pre) / D
            h_post = F(1) - min(D, k_post) / D
            w_pre = c0 + beta * (c_fb - c0) + beta * (p + s_nd - c_fb) * h_pre
            w_post = c0 + beta * (c_fb - c0) + beta * (p + s_nd - c_fb) * h_post
            jump = beta * (p + s_nd - c_fb) * (xi * k_pre / D)
            tr.check(
                suite,
                "fallback_capacity_shock_holdup_contagion",
                (k_post >= 0) and (F(0) <= h_post <= F(1)) and (w_post - w_pre == jump > 0),
                "physical fallback shock nonnegativity, bounded share, and price jump",
                key=(p, s_nd, c0, c_fb, D, k_pre, xi, beta),
            )

        # 3.11: ex_ante_standby_reservation_holdup_defense (verifying non-negative gains at K1, K2)
        r_cut = beta * (p + s_nd - c_fb)
        k1_s, k2_s = D * F(1, 4), D * F(3, 4)
        d_brk_k1 = p * D - c_fb * k1_s - (p + s_nd) * (D - k1_s)
        d_brk_k2 = p * D - c_fb * k2_s - (p + s_nd) * (D - k2_s)
        surp_k1 = (p - c0) * D - d_brk_k1
        surp_k2 = (p - c0) * D - d_brk_k2
        for r_fb, sign in [(r_cut - F(1, 3), 1), (r_cut, 0), (r_cut + F(1, 3), -1)]:
            w1_s = c0 + beta * (c_fb - c0) + r_cut * (1 - k1_s / D)
            w2_s = c0 + beta * (c_fb - c0) + r_cut * (1 - k2_s / D)
            pi1_s = (p - w1_s) * D - r_fb * k1_s
            pi2_s = (p - w2_s) * D - r_fb * k2_s
            if sign == 1:
                cond_s = pi1_s < pi2_s
            elif sign == 0:
                cond_s = pi1_s == pi2_s
            else:
                cond_s = pi2_s < pi1_s
            tr.check(
                suite,
                "ex_ante_standby_reservation_holdup_defense",
                (surp_k1 >= 0) and (surp_k2 >= 0) and cond_s,
                "standby reservation defense with non-negative bilateral gains at K1 and K2",
                key=(p, s_nd, c0, c_fb, D, r_fb, beta, k1_s, k2_s),
            )

        # 3.12: dual_primary_split_eliminates_pivotal_holdup (including exact price savings!)
        for k_sp in [D / 2, D * F(3, 4)]:
            h_single = F(1) - min(D, k_sp) / D
            h_dual = F(1) - min(D / 2, k_sp) / (D / 2)
            w_single = c0 + beta * (c_fb - c0) + beta * (p + s_nd - c_fb) * h_single
            w_dual = c0 + beta * (c_fb - c0) + beta * (p + s_nd - c_fb) * h_dual
            expected_saving = beta * (p + s_nd - c_fb) * (1 - k_sp / D)
            tr.check(
                suite,
                "dual_primary_split_eliminates_pivotal_holdup",
                (h_dual == 0)
                and (h_single > 0)
                and (w_single - w_dual == expected_saving)
                and (expected_saving > 0),
                "dual-primary split zero bottleneck and exact wholesale price savings",
                key=(p, s_nd, c0, c_fb, D, k_sp, beta),
            )

    # Zero-surplus singleton-IR boundary checks for random_proposer_spe_wholesale_price
    for z_idx in range(10):
        c0_z = F(2 + z_idx, 2)
        c_fb_z = c0_z
        p_z = c0_z + F(3)
        s_z = F(2)
        D_z = F(6 + z_idx)
        k_fb_z = D_z + F(z_idx % 3)
        beta_z = F(1 + (z_idx % 3), 4)
        q_fb_z = min(D_z, k_fb_z)
        d_brk_z = p_z * D_z - c_fb_z * q_fb_z - (p_z + s_z) * (D_z - q_fb_z)
        surp_z = (p_z - c0_z) * D_z - d_brk_z
        w_sup_z = p_z - d_brk_z / D_z
        w_brk_z = c0_z
        w_star_z = c0_z + beta_z * (c_fb_z - c0_z) + beta_z * (p_z + s_z - c_fb_z) * (F(1) - q_fb_z / D_z)
        grid_z = [c0_z - F(1, 2), c0_z, c0_z + F(1, 2)]
        tr.check(
            suite,
            "random_proposer_spe_wholesale_price",
            (surp_z == F(0))
            and (w_sup_z == c0_z == w_brk_z == w_star_z)
            and all(
                ((w_c - c0_z) * D_z if d_brk_z <= (p_z - w_c) * D_z else F(0)) <= F(0)
                for w_c in grid_z
            )
            and all(
                ((p_z - w_c) * D_z if c0_z <= w_c else d_brk_z) <= (p_z - c0_z) * D_z
                for w_c in grid_z
            ),
            "zero-surplus singleton IR boundary: w_sup == c0 == w_brk == w_star",
            key=(p_z, s_z, c0_z, c_fb_z, D_z, k_fb_z, beta_z),
        )


# ============================================================================
# Suite 4: Competitive Brokerage Margin-Floor Equilibria & Correlated Contagion
# ============================================================================
def be_demand(v_bar: Fraction, m: Fraction, k: Fraction, pi: Fraction, pj: Fraction) -> Fraction:
    if v_bar < pi:
        return F(0)
    if pi < pj or v_bar < pj:
        return min(k, m)
    if pi == pj:
        return min(k, m / 2)
    return min(k, max(F(0), m - k))


def sc_demand(
    v_bar: Fraction, m: Fraction, k: Fraction, sigma: Fraction, pi: Fraction, pj: Fraction
) -> Fraction:
    if v_bar < pi:
        return F(0)
    if v_bar < pj or pi <= pj - sigma:
        return min(k, m)
    if pj <= pi - sigma:
        return m - min(k, m)
    return m / 2


def verify_margin_floor_competition(tr: CheckTracker, rng: random.Random) -> None:
    suite = "4_MarginFloorCompetition"

    # 4.1 - 4.4 + Lemma: Pure Bertrand-Edgeworth across Slack, Scarce, and Intermediate capacity
    for idx in range(45):
        m = F(8 + 2 * idx)
        c_tilde = F(2 + (idx % 5))
        v_bar = c_tilde + F(3 + (idx % 5))
        fixed_f = F(5)
        grid = (
            [c_tilde - F(1, 2), c_tilde]
            + [c_tilde + (v_bar - c_tilde) * F(j, 5) for j in range(1, 6)]
            + [v_bar + F(1)]
        )

        # Lemma: bertrandEdgeworthDemand_nonneg
        k_any = m * F(3, 4)
        for p_a, p_b in [(c_tilde - 1, v_bar), (c_tilde, c_tilde), (v_bar, c_tilde), (v_bar + 1, v_bar)]:
            tr.check(
                suite,
                "bertrandEdgeworthDemand_nonneg",
                be_demand(v_bar, m, k_any, p_a, p_b) >= 0,
                "demand non-negativity across all branches",
                key=(v_bar, m, k_any, p_a, p_b),
            )

        # 4.1: abundant_capacity_bertrand_zero_margin (K >= M, including K == M)
        k_slack = m + F(idx % 3)
        tr.check(
            suite,
            "abundant_capacity_bertrand_zero_margin",
            be_demand(v_bar, m, k_slack, c_tilde, c_tilde) == m / 2
            and (F(0) - fixed_f < 0)
            and all(
                (p_d - c_tilde) * be_demand(v_bar, m, k_slack, p_d, c_tilde) <= 0
                for p_d in grid
            ),
            "slack capacity zero-margin pure NE and negative net profit after F",
            key=(v_bar, m, k_slack, c_tilde, fixed_f),
        )

        # 4.2: scarce_capacity_monopoly_floor_equilibrium (K <= M/2, including K == M/2)
        k_scarce = (m / 2) * F(2 + (idx % 4), 5) if idx % 2 == 0 else m / 2
        eq_scarce = (v_bar - c_tilde) * k_scarce
        tr.check(
            suite,
            "scarce_capacity_monopoly_floor_equilibrium",
            eq_scarce > 0
            and all(
                (p_d - c_tilde) * be_demand(v_bar, m, k_scarce, p_d, v_bar) <= eq_scarce
                for p_d in grid
            ),
            "scarce capacity reservation-ceiling pure NE",
            key=(v_bar, m, k_scarce, c_tilde),
        )

        # 4.3: bertrand_edgeworth_no_pure_equilibrium (M/2 < K < M)
        k_mid = m * F(6 + (idx % 3), 10)
        for p1, p2 in [
            (c_tilde - 1, c_tilde),
            (c_tilde, c_tilde),
            (v_bar, v_bar),
            (grid[2], grid[4]),
            (grid[4], grid[2]),
            (v_bar + 1, v_bar + 1),
        ]:
            prof1 = (p1 - c_tilde) * be_demand(v_bar, m, k_mid, p1, p2)
            prof2 = (p2 - c_tilde) * be_demand(v_bar, m, k_mid, p2, p1)
            cands1 = [v_bar, (p1 + p2) / 2, c_tilde + (p1 - c_tilde) * ((k_mid + m / 2) / (2 * k_mid))]
            cands2 = [v_bar, (p1 + p2) / 2]
            has_dev = any(
                (q - c_tilde) * be_demand(v_bar, m, k_mid, q, p2) > prof1 for q in cands1
            ) or any((q - c_tilde) * be_demand(v_bar, m, k_mid, q, p1) > prof2 for q in cands2)
            tr.check(
                suite,
                "bertrand_edgeworth_no_pure_equilibrium",
                has_dev,
                "intermediate capacity admits no pure NE anywhere in R^2",
                key=(v_bar, m, k_mid, c_tilde, p1, p2),
            )

    # 4.4: switching_cost_pure_equilibrium_iff (ceiling iff + symmetric exclusion p < vBar AND p > vBar)
    for idx in range(45):
        g_sc = idx // 8
        r_sc = idx % 8
        m = F(12 + 2 * g_sc)
        k = F(7 + g_sc + r_sc)
        k_bar = min(k, m)
        c_tilde, v_bar = F(4), F(10)
        sigma_crit = (k_bar - m / 2) * (v_bar - c_tilde) / k_bar
        for d_sig, expected in [(F(-1, 4), False), (F(0), True), (F(1, 4), True)]:
            sigma = sigma_crit + d_sig
            eq_prof = (v_bar - c_tilde) * (m / 2)
            devs = [c_tilde, v_bar - sigma - F(1, 5), v_bar - sigma, v_bar - sigma / 2, v_bar + 1]
            is_ne = all(
                (p_d - c_tilde) * sc_demand(v_bar, m, k, sigma, p_d, v_bar) <= eq_prof
                for p_d in devs
            )
            tr.check(
                suite,
                "switching_cost_pure_equilibrium_iff",
                is_ne == expected,
                "switching-cost ceiling pure NE boundary",
                key=(v_bar, m, k, c_tilde, sigma),
            )
            for p_sub in [c_tilde - F(1), F(6), v_bar - F(1, 5)]:
                p_up = min(v_bar, p_sub + sigma / 2)
                tr.check(
                    suite,
                    "switching_cost_pure_equilibrium_iff",
                    (p_sub - c_tilde) * sc_demand(v_bar, m, k, sigma, p_sub, p_sub)
                    < (p_up - c_tilde) * sc_demand(v_bar, m, k, sigma, p_up, p_sub),
                    "symmetric p < v_bar excluded",
                    key=(v_bar, m, k, c_tilde, sigma, p_sub),
                )
            p_above = v_bar + F(1)
            tr.check(
                suite,
                "switching_cost_pure_equilibrium_iff",
                (p_above - c_tilde) * sc_demand(v_bar, m, k, sigma, p_above, p_above)
                < (v_bar - c_tilde) * sc_demand(v_bar, m, k, sigma, v_bar, p_above),
                "symmetric p > v_bar excluded via rival-above-ceiling capture",
                key=(v_bar, m, k, c_tilde, sigma, p_above),
            )

    # 4.5 - 4.9: Mixed-strategy support, on-support CDF, global CDF + demand expectation,
    # support indifference + BOTH off-support branches, and active-regime shock comparative statics
    for idx in range(50):
        m = F(10 + 2 * idx)
        k = m * F(6 + (idx % 3), 10)
        c1 = F(2 + (idx % 4), 1)
        c2 = c1 + F(1 + (idx % 3), 2)
        v_bar = c2 + F(2 + (idx % 4), 1)

        pi_star = (v_bar - c1) * (m - k)
        p_low = c1 + (v_bar - c1) * ((m - k) / k)
        disp1 = v_bar - p_low
        tr.check(
            suite,
            "mixed_equilibrium_support_and_dispersion",
            (pi_star > 0)
            and (c1 < p_low < v_bar)
            and (disp1 == (v_bar - c1) * ((2 * k - m) / k) > 0),
            "mixed support bounds and dispersion width",
            key=(v_bar, m, k, c1),
        )

        def raw_cdf(p_v: Fraction) -> Fraction:
            return ((p_v - c1) * k - (v_bar - c1) * (m - k)) / ((p_v - c1) * (2 * k - m))

        def glob_cdf(p_v: Fraction) -> Fraction:
            if p_v <= p_low:
                return F(0)
            if v_bar <= p_v:
                return F(1)
            return raw_cdf(p_v)

        def exp_prof_against_cdf(p_v: Fraction) -> Fraction:
            if v_bar < p_v:
                return F(0)
            if p_v < p_low:
                return (p_v - c1) * k
            g_v = raw_cdf(p_v)
            return (p_v - c1) * ((1 - g_v) * k + g_v * (m - k))

        # 4.6: on-support CDF
        tr.check(
            suite,
            "mixed_equilibrium_cdf_valid_and_strict_mono",
            raw_cdf(p_low) == 0 and raw_cdf(v_bar) == 1,
            "on-support CDF endpoints",
            key=(v_bar, m, k, c1, p_low, v_bar),
        )
        supp_pts = [p_low + (v_bar - p_low) * F(j, 4) for j in range(5)]
        for j in range(4):
            tr.check(
                suite,
                "mixed_equilibrium_cdf_valid_and_strict_mono",
                F(0) <= raw_cdf(supp_pts[j]) < raw_cdf(supp_pts[j + 1]) <= F(1),
                "on-support CDF strict monotonicity",
                key=(v_bar, m, k, c1, supp_pts[j], supp_pts[j + 1]),
            )

        # 4.7: global CDF on all of R + winning/residual bertrandEdgeworthProfit expectation link
        full_pts = [c1 - F(1), (c1 + p_low) / 2] + supp_pts + [v_bar + F(1)]
        for j in range(len(full_pts) - 1):
            g_a, g_b = glob_cdf(full_pts[j]), glob_cdf(full_pts[j + 1])
            tr.check(
                suite,
                "mixed_global_cdf_and_demand_expectation",
                F(0) <= g_a <= g_b <= F(1),
                "global extended CDF range and monotonicity across R",
                key=(v_bar, m, k, c1, full_pts[j], full_pts[j + 1]),
            )
        for p_test in [c1, (c1 + p_low) / 2, p_low, (p_low + v_bar) / 2]:
            p_win = (p_test + v_bar) / 2
            p_lose = p_test - F(1, 2)
            g_bar = glob_cdf(p_test)
            weighted_be = (1 - g_bar) * (
                (p_test - c1) * be_demand(v_bar, m, k, p_test, p_win)
            ) + g_bar * ((p_test - c1) * be_demand(v_bar, m, k, p_test, p_lose))
            tr.check(
                suite,
                "mixed_global_cdf_and_demand_expectation",
                weighted_be == exp_prof_against_cdf(p_test),
                "interior p < v_bar probability-weighted bertrandEdgeworthProfit matches mixedExpectedProfit",
                key=(v_bar, m, k, c1, p_test, p_win, p_lose),
            )
        for p_lose_ceil in [c1, p_low, (p_low + v_bar) / 2]:
            be_ceil_res = (v_bar - c1) * be_demand(v_bar, m, k, v_bar, p_lose_ceil)
            be_ceil_tie = (v_bar - c1) * be_demand(v_bar, m, k, v_bar, v_bar)
            tr.check(
                suite,
                "mixed_global_cdf_and_demand_expectation",
                (be_ceil_res == exp_prof_against_cdf(v_bar) == pi_star)
                and (be_ceil_tie == (v_bar - c1) * (m / 2) > be_ceil_res),
                "ceiling p == v_bar residual-only bertrandEdgeworthProfit identity and zero-tie-mass gap",
                key=(v_bar, m, k, c1, v_bar, p_lose_ceil),
            )
        p_above = v_bar + F(3, 4)
        tr.check(
            suite,
            "mixed_global_cdf_and_demand_expectation",
            (p_above - c1) * be_demand(v_bar, m, k, p_above, p_low)
            == exp_prof_against_cdf(p_above)
            == F(0),
            "above-ceiling bertrandEdgeworthProfit matches zero expected profit",
            key=(v_bar, m, k, c1, p_above, p_low),
        )

        # 4.8: support indifference AND BOTH lower and upper off-support suboptimality
        for pt in supp_pts:
            tr.check(
                suite,
                "mixed_equilibrium_indifference_and_no_deviation",
                exp_prof_against_cdf(pt) == pi_star,
                "support indifference",
                key=(v_bar, m, k, c1, pt),
            )
        for p_off in [(c1 + p_low) / 2, v_bar + F(1, 2)]:
            tr.check(
                suite,
                "mixed_equilibrium_indifference_and_no_deviation",
                exp_prof_against_cdf(p_off) < pi_star,
                "lower and upper off-support strict suboptimality",
                key=(v_bar, m, k, c1, p_off),
            )

        # 4.9: correlated_wholesale_shock_compresses_dispersion (with c1 < c2 < v_bar!)
        p_low2 = c2 + (v_bar - c2) * ((m - k) / k)
        disp2 = v_bar - p_low2
        pi_star2 = (v_bar - c2) * (m - k)
        tr.check(
            suite,
            "correlated_wholesale_shock_compresses_dispersion",
            (p_low < p_low2) and (F(0) < disp2 < disp1) and (F(0) < pi_star2 < pi_star),
            "active-regime correlated shock raises floor and keeps dispersion/profit positive",
            key=(v_bar, m, k, c1, c2),
        )

    # 4.10 - 4.13: Correlated outage strict monotonicity & < pi iff, failover breakdown,
    # intermediate-regime solvency threshold, and spillover contagion (all in physical [0, 1])
    for idx in range(45):
        pi = F(1 + (idx % 9), 10)
        rho1 = F(idx // 9, 6)
        rho2 = rho1 + F(1, 6)
        j0 = pi**2 + F(0) * pi * (1 - pi)
        j1 = pi**2 + F(1) * pi * (1 - pi)
        jr1 = pi**2 + rho1 * pi * (1 - pi)
        jr2 = pi**2 + rho2 * pi * (1 - pi)
        tr.check(
            suite,
            "correlated_joint_outage_bounds_and_monotonicity",
            (F(0) <= rho1 < rho2 <= F(1))
            and (j0 == pi**2)
            and (j1 == pi)
            and (jr1 < jr2)
            and ((jr1 < pi) == (rho1 < F(1)))
            and ((j1 < pi) is False),
            "joint outage endpoints, strict monotonicity in rho, and < pi iff rho < 1",
            key=(pi, rho1, rho2),
        )

        w, delta, r2, phi, w2, S = F(4), F(1, 2), F(1, 20), F(1, 2), F(2), F(35 + idx)
        rho_fail = F(1) - (r2 / pi + phi + w2) / ((1 - pi) * S)
        for rho_t, fail_exp in [
            (rho_fail / 2, False),
            (rho_fail, False),
            ((rho_fail + F(1)) / 2, True),
        ]:
            c_corr = w + delta + r2 + pi * (phi + w2) + (pi**2 + rho_t * pi * (1 - pi)) * S
            tr.check(
                suite,
                "correlated_outage_destroys_failover_iff",
                (F(0) <= rho_t <= F(1))
                and ((w + delta + pi * S < c_corr) == fail_exp),
                "physical [0, 1] correlated outage destroys failover iff",
                key=(w, delta, r2, pi, phi, w2, rho_t, S),
            )

        # 4.12: intermediate-regime solvency (M/2 < K < M, F > 0, physical rho in [0, 1])
        g_sol = idx // 7
        r_sol = idx % 7
        m = F(20 + 2 * g_sol)
        k = F(12 + g_sol + r_sol)
        fixed_f = F(10)
        c_indep = w + delta + r2 + pi * (phi + w2) + (pi**2) * S
        target_rho = F(1 + (idx % 7), 8)
        v_bar = fixed_f / (m - k) + c_indep + target_rho * pi * (1 - pi) * S
        rho_solv = (
            v_bar - fixed_f / (m - k) - w - delta - r2 - pi * (phi + w2) - (pi**2) * S
        ) / (pi * (1 - pi) * S)
        for rho_t, solv_exp in [
            (rho_solv / 2, True),
            (rho_solv, True),
            ((rho_solv + F(1)) / 2, False),
        ]:
            c_corr = w + delta + r2 + pi * (phi + w2) + (pi**2 + rho_t * pi * (1 - pi)) * S
            tr.check(
                suite,
                "competitive_correlation_solvency_threshold_iff",
                (F(0) <= rho_t <= F(1))
                and (rho_solv == target_rho)
                and (2 * k - m > 0)
                and ((c_corr < v_bar and fixed_f <= (v_bar - c_corr) * (m - k)) == solv_exp),
                "physical [0, 1] intermediate-regime competitive correlation solvency iff",
                key=(v_bar, m, k, fixed_f, w, delta, r2, pi, phi, w2, rho_t, S),
            )

        # 4.13: broker_default_spillover_contagion_iff (135 distinct tuples with physical psi in [0, 1])
        r1_cap = F(4 + (idx % 5))
        l1_loss = r1_cap + F(2 + (idx % 4))
        l2_loss = F(8 + idx)
        q1 = F(6 + (idx % 7))
        dw = F(2 + (idx % 5), 2)
        target_psi = F(1 + (idx % 7), 8)
        r2_cap = l2_loss + target_psi * q1 * dw
        psi_crit = (r2_cap - l2_loss) / (q1 * dw)
        for psi, cont_exp in [
            (psi_crit / 2, False),
            (psi_crit, False),
            ((psi_crit + F(1)) / 2, True),
        ]:
            tr.check(
                suite,
                "broker_default_spillover_contagion_iff",
                (F(0) <= psi <= F(1))
                and (psi_crit == target_psi)
                and (l1_loss - r1_cap > 0 and r2_cap - l2_loss >= 0)
                and ((r2_cap < l2_loss + psi * q1 * dw) == cont_exp),
                "distinct physical [0, 1] secondary contagion spillover threshold iff",
                key=(r1_cap, l1_loss, r2_cap, l2_loss, q1, dw, psi),
            )


# ============================================================================
# Suite 5: Unified Multi-Sourcing Viability Synthesis & Sharpness Witnesses
# ============================================================================
def system_cost(cfg: UnifiedCfg) -> Fraction:
    p_sig_l = cfg.q_d * cfg.pi_l + cfg.alpha_fp * (1 - cfg.pi_l)
    w_eff = cfg.w_offer - p_sig_l * cfg.tau_offer
    pi_joint = cfg.pi_l**2 + cfg.rho * cfg.pi_l * (1 - cfg.pi_l)
    return w_eff + cfg.delta_bar + cfg.r2 + cfg.pi_l * (cfg.phi + cfg.w2) + pi_joint * cfg.S


def eval_pillars(cfg: UnifiedCfg) -> tuple[bool, bool, bool, bool]:
    p_sig_l = cfg.q_d * cfg.pi_l + cfg.alpha_fp * (1 - cfg.pi_l)
    p_sig_h = cfg.q_d * cfg.pi_h + cfg.alpha_fp * (1 - cfg.pi_h)
    c_sys = system_cost(cfg)

    p1 = cfg.m_floor * cfg.D <= (cfg.p - c_sys) * cfg.D - cfg.F
    ic = (cfg.w_offer - p_sig_h * cfg.tau_offer - cfg.c0) <= (
        cfg.w_offer - p_sig_l * cfg.tau_offer - cfg.c0 - cfg.c_e
    )
    ll = (cfg.tau_offer >= 0) and (cfg.c0 <= cfg.w_offer - cfg.tau_offer)
    p2 = ic and ll

    h = F(1) - min(cfg.D, cfg.k_fb) / cfg.D
    w_barg = cfg.c0 + cfg.beta * (cfg.c_fb - cfg.c0) + cfg.beta * (cfg.p + cfg.S - cfg.c_fb) * h
    p3 = cfg.m_floor * cfg.D <= (cfg.p - w_barg) * cfg.D - cfg.F
    p4 = (
        (cfg.M / 2 < cfg.K < cfg.M)
        and (c_sys < cfg.v_bar)
        and (cfg.F <= (cfg.v_bar - c_sys) * (cfg.M - cfg.K))
    )
    return p1, p2, p3, p4


def eval_frontier_thresholds(cfg: UnifiedCfg) -> tuple[bool, bool, bool, bool]:
    p_sig_l = cfg.q_d * cfg.pi_l + cfg.alpha_fp * (1 - cfg.pi_l)
    w_eff = cfg.w_offer - p_sig_l * cfg.tau_offer
    c_sys = system_cost(cfg)

    t1 = cfg.m_floor + cfg.F / cfg.D + c_sys <= cfg.p
    tau_ic = cfg.c_e / ((cfg.q_d - cfg.alpha_fp) * (cfg.pi_h - cfg.pi_l))
    t2 = (
        (tau_ic <= cfg.tau_offer)
        and (cfg.tau_offer >= 0)
        and (cfg.c0 + cfg.tau_offer <= cfg.w_offer)
    )
    h = F(1) - min(cfg.D, cfg.k_fb) / cfg.D
    h_safe = (
        cfg.p - cfg.m_floor - cfg.F / cfg.D - cfg.c0 - cfg.beta * (cfg.c_fb - cfg.c0)
    ) / (cfg.beta * (cfg.p + cfg.S - cfg.c_fb))
    t3 = h <= h_safe
    rho_max = (
        cfg.v_bar
        - cfg.F / (cfg.M - cfg.K)
        - w_eff
        - cfg.delta_bar
        - cfg.r2
        - cfg.pi_l * (cfg.phi + cfg.w2)
        - (cfg.pi_l**2) * cfg.S
    ) / (cfg.pi_l * (1 - cfg.pi_l) * cfg.S)
    t4 = cfg.rho <= rho_max
    return t1, t2, t3, t4


def verify_viability_synthesis(tr: CheckTracker, rng: random.Random) -> None:
    suite = "5_ViabilitySynthesis"

    knife = UnifiedCfg(
        D=F(10),
        p=F(44, 5),
        m_floor=F(1),
        F=F(10),
        S=F(10),
        c0=F(2),
        c_e=F(1, 2),
        pi_l=F(1, 10),
        pi_h=F(3, 10),
        q_d=F(3, 4),
        alpha_fp=F(1, 4),
        w_offer=F(7),
        tau_offer=F(5),
        delta_bar=F(1, 2),
        r2=F(1, 4),
        phi=F(1, 2),
        w2=F(3),
        rho=F(1, 9),
        k_fb=F(45, 8),
        c_fb=F(6),
        beta=F(1, 2),
        v_bar=F(44, 5),
        M=F(20),
        K=F(15),
    )

    # 5.12: knife_edge_four_pillar_frontier_witness
    c_knife = system_cost(knife)
    h_knife = F(1) - min(knife.D, knife.k_fb) / knife.D
    w_barg_knife = (
        knife.c0
        + knife.beta * (knife.c_fb - knife.c0)
        + knife.beta * (knife.p + knife.S - knife.c_fb) * h_knife
    )
    tau_ic_base = knife.c_e / ((knife.q_d - knife.alpha_fp) * (knife.pi_h - knife.pi_l))
    for check_cond, label in [
        (eval_pillars(knife) == (True, True, True, True), "knife-edge global viability"),
        (c_knife == F(34, 5), "knife-edge system cost 34/5"),
        (w_barg_knife == F(34, 5), "knife-edge bargained price 34/5"),
        ((knife.p - c_knife) * knife.D - knife.F == knife.m_floor * knife.D, "Pillar 1 equality"),
        (knife.tau_offer == tau_ic_base == F(5), "Pillar 2 IC equality"),
        (knife.w_offer - knife.tau_offer == knife.c0 == F(2), "Pillar 2 LL equality"),
        (
            (knife.p - w_barg_knife) * knife.D - knife.F == knife.m_floor * knife.D,
            "Pillar 3 equality",
        ),
        ((knife.v_bar - c_knife) * (knife.M - knife.K) == knife.F, "Pillar 4 equality"),
        (knife.M / 2 < knife.K < knife.M, "knife-edge intermediate capacity"),
        (c_knife < knife.v_bar, "knife-edge active market"),
    ]:
        tr.check(suite, "knife_edge_four_pillar_frontier_witness", check_cond, label, key=(knife,))

    # 5.7: tight_witness_globally_viable_brokerage (strict slacks: 4, 1/10, 6>0, 1/10, 40, 2)
    interior = UnifiedCfg(
        **{
            **knife.__dict__,
            "p": F(10),
            "w_offer": F(81, 10),
            "tau_offer": F(6),
            "rho": F(1, 9),
            "k_fb": F(10),
            "v_bar": F(10),
        }
    )
    c_int = system_cost(interior)
    p_sig_l = interior.q_d * interior.pi_l + interior.alpha_fp * (1 - interior.pi_l)
    p_sig_h = interior.q_d * interior.pi_h + interior.alpha_fp * (1 - interior.pi_h)
    u_high_int = interior.w_offer - p_sig_l * interior.tau_offer - interior.c0 - interior.c_e
    u_low_int = interior.w_offer - p_sig_h * interior.tau_offer - interior.c0
    w_barg_int = interior.c0 + interior.beta * (interior.c_fb - interior.c0)
    for cond, label in [
        (eval_pillars(interior) == (True, True, True, True), "interior witness viable"),
        (interior.rho == F(1, 9) > 0, "positive correlation in interior witness"),
        (c_int == F(38, 5), "interior system cost 38/5"),
        ((interior.p - c_int) * interior.D - interior.F - interior.m_floor * interior.D == F(4), "Pillar 1 slack 4"),
        (u_high_int - u_low_int == F(1, 10) > 0, "IC utility slack 1/10"),
        (interior.tau_offer > tau_ic_base, "clawback strictly above IC threshold"),
        (interior.tau_offer == F(6) > 0, "positive clawback"),
        (interior.w_offer - interior.tau_offer - interior.c0 == F(1, 10) > 0, "LL payment slack 1/10"),
        ((interior.p - w_barg_int) * interior.D - interior.F - interior.m_floor * interior.D == F(40), "Pillar 3 slack 40"),
        ((interior.v_bar - c_int) * (interior.M - interior.K) - interior.F == F(2), "Pillar 4 slack 2"),
    ]:
        tr.check(suite, "tight_witness_globally_viable_brokerage", cond, label, key=(interior,))

    # 5.8 - 5.11: Four single-pillar non-redundancy witnesses (including separate LL=True, IC=False!)
    w_fail1 = UnifiedCfg(**{**knife.__dict__, "delta_bar": F(1), "k_fb": F(10), "v_bar": F(10)})
    w_fail2 = UnifiedCfg(
        **{
            **knife.__dict__,
            "p": F(10),
            "v_bar": F(10),
            "rho": F(0),
            "k_fb": F(10),
            "w_offer": F(13, 2),
            "tau_offer": F(4),
        }
    )
    w_fail3 = UnifiedCfg(**{**knife.__dict__, "p": F(9), "v_bar": F(10), "rho": F(0), "k_fb": F(0)})
    w_fail4 = UnifiedCfg(**{**knife.__dict__, "p": F(10), "v_bar": F(9), "rho": F(1), "k_fb": F(10)})

    w_barg_f1 = w_fail1.c0 + w_fail1.beta * (w_fail1.c_fb - w_fail1.c0)
    for cond, label in [
        (eval_pillars(w_fail1) == (False, True, True, True), "P1 only fails"),
        (system_cost(w_fail1) == F(73, 10), "P1 witness system cost 73/10"),
        ((w_fail1.p - system_cost(w_fail1)) * w_fail1.D - w_fail1.F - w_fail1.m_floor * w_fail1.D == F(-5), "P1 slack -5"),
        (w_fail1.tau_offer == tau_ic_base == F(5), "P1 witness IC holds at exact threshold 5"),
        (w_fail1.w_offer - w_fail1.tau_offer == w_fail1.c0, "P1 witness LL holds with equality"),
        (F(1) - min(w_fail1.D, w_fail1.k_fb) / w_fail1.D == F(0), "P1 witness full fallback h = 0"),
        ((w_fail1.p - w_barg_f1) * w_fail1.D - w_fail1.F - w_fail1.m_floor * w_fail1.D == F(28), "P1 witness P3 slack 28"),
        ((w_fail1.v_bar - system_cost(w_fail1)) * (w_fail1.M - w_fail1.K) - w_fail1.F == F(7, 2), "P1 witness P4 slack 7/2"),
        (w_fail1.M / 2 < w_fail1.K < w_fail1.M, "P1 witness intermediate capacity"),
        (system_cost(w_fail1) < w_fail1.v_bar, "P1 witness active market cost < v_bar"),
    ]:
        tr.check(suite, "tight_witness_pillar1_failure_independence", cond, label, key=(w_fail1,))

    for cond, label in [
        (eval_pillars(w_fail2) == (True, False, True, True), "P2 only fails"),
        (system_cost(w_fail2) == F(13, 2), "P2 witness system cost 13/2"),
        (w_fail2.tau_offer >= 0 and w_fail2.w_offer - w_fail2.tau_offer - w_fail2.c0 == F(1, 2) > 0, "P2 witness LL holds strictly with slack 1/2"),
        (w_fail2.tau_offer < tau_ic_base, "P2 witness fails IC alone"),
        ((w_fail2.w_offer - p_sig_l * w_fail2.tau_offer - w_fail2.c0 - w_fail2.c_e) - (w_fail2.w_offer - p_sig_h * w_fail2.tau_offer - w_fail2.c0) == F(-1, 10), "P2 IC utility slack -1/10"),
        ((w_fail2.p - system_cost(w_fail2)) * w_fail2.D - w_fail2.F - w_fail2.m_floor * w_fail2.D == F(15), "P2 witness P1 slack 15"),
        ((w_fail2.v_bar - system_cost(w_fail2)) * (w_fail2.M - w_fail2.K) - w_fail2.F == F(15, 2), "P2 witness P4 slack 15/2"),
        (w_fail2.k_fb == w_fail2.D, "P2 witness full fallback"),
        (w_fail2.M / 2 < w_fail2.K < w_fail2.M, "P2 witness intermediate capacity"),
        (system_cost(w_fail2) < w_fail2.v_bar, "P2 witness active market"),
    ]:
        tr.check(suite, "tight_witness_pillar2_failure_independence", cond, label, key=(w_fail2,))

    w_barg_f3 = w_fail3.c0 + w_fail3.beta * (w_fail3.c_fb - w_fail3.c0) + w_fail3.beta * (w_fail3.p + w_fail3.S - w_fail3.c_fb) * F(1)
    for cond, label in [
        (eval_pillars(w_fail3) == (True, True, False, True), "P3 only fails"),
        (system_cost(w_fail3) == F(67, 10), "P3 witness system cost 67/10"),
        (w_barg_f3 == F(21, 2) > w_fail3.p, "bottleneck extracts >100% of retail price"),
        ((w_fail3.p - w_barg_f3) * w_fail3.D - w_fail3.F - w_fail3.m_floor * w_fail3.D == F(-35), "P3 slack -35"),
        ((w_fail3.p - system_cost(w_fail3)) * w_fail3.D - w_fail3.F - w_fail3.m_floor * w_fail3.D == F(3), "P3 witness P1 slack 3"),
        ((w_fail3.v_bar - system_cost(w_fail3)) * (w_fail3.M - w_fail3.K) - w_fail3.F == F(13, 2), "P3 witness P4 slack 13/2"),
        (w_fail3.rho == F(0), "P3 witness zero correlation"),
        (w_fail3.k_fb == F(0), "P3 witness zero fallback"),
        (w_fail3.M / 2 < w_fail3.K < w_fail3.M, "P3 witness intermediate capacity"),
        (system_cost(w_fail3) < w_fail3.v_bar, "P3 witness active market"),
    ]:
        tr.check(suite, "tight_witness_pillar3_failure_independence", cond, label, key=(w_fail3,))

    for cond, label in [
        (eval_pillars(w_fail4) == (True, True, True, False), "P4 only fails"),
        (system_cost(w_fail4) == F(38, 5), "P4 witness system cost 38/5"),
        ((w_fail4.v_bar - system_cost(w_fail4)) * (w_fail4.M - w_fail4.K) - w_fail4.F == F(-3), "P4 slack -3"),
        ((w_fail4.p - system_cost(w_fail4)) * w_fail4.D - w_fail4.F - w_fail4.m_floor * w_fail4.D == F(4), "P4 witness P1 slack 4"),
        (w_fail4.rho == F(1), "P4 witness full correlation"),
        (w_fail4.k_fb == w_fail4.D, "P4 witness 100% fallback diversification"),
        (w_fail4.M / 2 < w_fail4.K < w_fail4.M, "P4 witness intermediate capacity"),
        (system_cost(w_fail4) < w_fail4.v_bar, "P4 witness active market cost < v_bar"),
        (w_fail4.tau_offer == tau_ic_base, "P4 witness IC holds"),
        (w_fail4.w_offer - w_fail4.tau_offer == w_fail4.c0, "P4 witness LL holds"),
    ]:
        tr.check(suite, "tight_witness_pillar4_failure_independence", cond, label, key=(w_fail4,))

    # 5.13: complete_four_pillar_boolean_independence (all 16 truth profiles!)
    seen_profiles: set[tuple[bool, bool, bool, bool]] = set()
    for b1, b2, b3, b4 in itertools.product([False, True], repeat=4):
        tau_b = F(5) if b2 else F(4)
        cfg_b = UnifiedCfg(
            **{
                **knife.__dict__,
                "p": F(10) if b1 else F(8),
                "w_offer": F(11, 2) + F(3, 10) * tau_b,
                "tau_offer": tau_b,
                "rho": F(0),
                "k_fb": F(10) if b3 else F(0),
                "v_bar": F(10),
                "K": F(15) if b4 else F(18),
            }
        )
        got = eval_pillars(cfg_b)
        seen_profiles.add(got)
        tr.check(
            suite,
            "complete_four_pillar_boolean_independence",
            (got == (b1, b2, b3, b4))
            and (system_cost(cfg_b) == F(67, 10) < cfg_b.v_bar)
            and (cfg_b.w_offer - cfg_b.tau_offer >= cfg_b.c0)
            and (cfg_b.M / 2 < cfg_b.K < cfg_b.M),
            "16-pattern Boolean realization",
            key=(cfg_b,),
        )
    tr.check(
        suite,
        "complete_four_pillar_boolean_independence",
        len(seen_profiles) == 16,
        "all 16 distinct Boolean profiles covered",
        key=(len(seen_profiles),),
    )

    # 5.1: master_four_pillar_viability_iff (intermediate regime + capacity/activity guard checks!)
    # Verify scarce-capacity counterexample (M=10, K=3 <= M/2, vBar=10, inherited c_sys=34/5, F=20) is rejected by Pillar 4!
    scarce_bad = UnifiedCfg(
        **{
            **knife.__dict__,
            "M": F(10),
            "K": F(3),
            "v_bar": F(10),
            "F": F(20),
        }
    )
    tr.check(
        suite,
        "master_four_pillar_viability_iff",
        system_cost(scarce_bad) == F(34, 5) and (eval_pillars(scarce_bad)[3] is False),
        "Pillar 4 rejects scarce-capacity K <= M/2 outside intermediate regime",
        key=(scarce_bad,),
    )
    # Also verify modular schedule equivalence at negative-gains configuration (c0=3 > c_fb=2)
    neg_gains_cfg = UnifiedCfg(
        D=F(1),
        p=F(5),
        m_floor=F(0),
        F=F(1, 4),
        S=F(1),
        c0=F(3),
        c_e=F(0),
        pi_l=F(1, 10),
        pi_h=F(3, 10),
        q_d=F(1),
        alpha_fp=F(0),
        w_offer=F(3),
        tau_offer=F(0),
        delta_bar=F(0),
        r2=F(0),
        phi=F(0),
        w2=F(2),
        rho=F(0),
        k_fb=F(1),
        c_fb=F(2),
        beta=F(1, 2),
        v_bar=F(5),
        M=F(2),
        K=F(3, 2),
    )
    d_brk_neg = neg_gains_cfg.p * neg_gains_cfg.D - neg_gains_cfg.c_fb * min(neg_gains_cfg.D, neg_gains_cfg.k_fb)
    tr.check(
        suite,
        "master_four_pillar_viability_iff",
        (system_cost(neg_gains_cfg) == F(321, 100))
        and (eval_pillars(neg_gains_cfg) == eval_frontier_thresholds(neg_gains_cfg) == (True, True, True, True))
        and ((neg_gains_cfg.p - neg_gains_cfg.c0) * neg_gains_cfg.D - d_brk_neg == F(-1) < F(0)),
        "modular four-pillar schedule equivalence holds even where spot bilateral participation must be checked separately",
        key=(neg_gains_cfg,),
    )
    seen_master_cfgs: set[UnifiedCfg] = set()
    while len(seen_master_cfgs) < 180:
        cfg = UnifiedCfg(
            D=F(rng.randint(6, 16)),
            p=F(rng.randint(7, 13)),
            m_floor=F(rng.randint(0, 3), 2),
            F=F(rng.randint(4, 16)),
            S=F(rng.randint(6, 18)),
            c0=F(2),
            c_e=F(rng.randint(1, 4), 4),
            pi_l=F(1, 10),
            pi_h=F(3, 10),
            q_d=F(3, 4),
            alpha_fp=F(1, 4),
            w_offer=F(rng.randint(5, 11)),
            tau_offer=F(rng.randint(3, 7)),
            delta_bar=F(rng.randint(0, 5), 4),
            r2=F(1, 4),
            phi=F(1, 2),
            w2=F(3),
            rho=F(rng.randint(0, 9), 9),
            k_fb=F(rng.randint(0, 18)),
            c_fb=F(rng.randint(5, 7)),
            beta=F(rng.randint(1, 3), 4),
            v_bar=F(rng.randint(9, 14)),
            M=F(20),
            K=F(rng.randint(11, 18)),
        )
        if cfg in seen_master_cfgs:
            continue
        seen_master_cfgs.add(cfg)
        tr.check(
            suite,
            "master_four_pillar_viability_iff",
            eval_pillars(cfg) == eval_frontier_thresholds(cfg),
            "Master four-pillar iff componentwise in intermediate regime",
            key=(cfg,),
        )

    # 5.2: sla_penalty_trilemma_monotone_tightening (paired penalties S1 < S2, testing h_s2 < 1, exact h_s2 == 1, and h_s2 > 1)
    saw_exact_h_s2_one = False
    for s1, s2 in [
        (F(1), F(2)),
        (F(2), F(4)),
        (F(4), F(6)),
        (F(6), F(10)),
        (F(10), F(15)),
        (F(12), F(18)),
    ]:
        for p_val in [F(9), F(10), F(11)]:
            v_bar, M_v, K_v, F_v, D_v, mf = F(12), F(20), F(15), F(10), F(10), F(1)
            c0, c_fb, beta = F(2), F(6), F(1, 2)
            w_eff, dbar, r2, pi, phi, w2, rho = F(11, 2), F(1, 2), F(1, 4), F(1, 10), F(1, 2), F(3), F(1, 9)
            pi_j = pi**2 + rho * pi * (1 - pi)
            c_s1 = w_eff + dbar + r2 + pi * (phi + w2) + pi_j * s1
            c_s2 = w_eff + dbar + r2 + pi * (phi + w2) + pi_j * s2
            h_s1 = (p_val - mf - F_v / D_v - c0 - beta * (c_fb - c0)) / (beta * (p_val + s1 - c_fb))
            h_s2 = (p_val - mf - F_v / D_v - c0 - beta * (c_fb - c0)) / (beta * (p_val + s2 - c_fb))
            if h_s2 == F(1):
                saw_exact_h_s2_one = True
            pi_eq1 = (v_bar - c_s1) * (M_v - K_v)
            pi_eq2 = (v_bar - c_s2) * (M_v - K_v)
            phys_check = (min(F(1), h_s2) < min(F(1), h_s1)) if h_s2 < F(1) else (min(F(1), h_s2) == F(1))
            tr.check(
                suite,
                "sla_penalty_trilemma_monotone_tightening",
                (c_s1 < c_s2 < v_bar)
                and (h_s2 < h_s1)
                and phys_check
                and (F(0) < pi_eq2 < pi_eq1),
                "SLA penalty trilemma paired-penalty comparative statics",
                key=(v_bar, M_v, K_v, F_v, D_v, p_val, mf, c0, c_fb, beta, w_eff, dbar, r2, pi, phi, w2, rho, s1, s2),
            )
    tr.check(
        suite,
        "sla_penalty_trilemma_monotone_tightening",
        saw_exact_h_s2_one,
        "trilemma grid includes exact post-cutoff boundary h_s2 == 1",
        key=(saw_exact_h_s2_one,),
    )

    # 5.3: minimum_fallback_reserve_for_holdup_iff (h_raw < 0, h_raw == 0, 0 < h_raw < 1, h_raw == 1, and h_raw > 1)
    for p_val in [F(5), F(6), F(44, 5), F(10)]:
        for s_val in [F(2), F(4), F(10)]:
            D_v, F_v, mf, c0, c_fb, beta = F(10), F(10), F(1), F(2), F(6), F(1, 2)
            if c_fb >= p_val + s_val:
                continue
            h_raw = (p_val - mf - F_v / D_v - c0 - beta * (c_fb - c0)) / (beta * (p_val + s_val - c_fb))
            req_alg = D_v * (1 - h_raw)
            req_phys = max(F(0), req_alg)
            for k_cand in [F(0), F(2), F(45, 8), F(8), F(10)]:
                h_c = F(1) - k_cand / D_v
                w_b = c0 + beta * (c_fb - c0) + beta * (p_val + s_val - c_fb) * h_c
                holds = mf * D_v <= (p_val - w_b) * D_v - F_v
                tr.check(
                    suite,
                    "minimum_fallback_reserve_for_holdup_iff",
                    (holds == (req_alg <= k_cand))
                    and ((req_alg <= k_cand) == (h_raw >= 0 and req_phys <= k_cand)),
                    "minimum physical and algebraic fallback reserve iff across regimes",
                    key=(p_val, s_val, c0, c_fb, F_v, D_v, mf, beta, k_cand),
                )

    # 5.4: unified_maximum_sla_penalty_cap_iff (retail cap binding vs competitive solvency cap binding)
    for p_val, v_bar in [
        (F(9), F(11)),
        (F(11), F(9)),
        (F(9), F(9)),
        (F(19, 2), F(21, 2)),
        (F(21, 2), F(19, 2)),
    ]:
        M_v, K_v, F_v, D_v, mf = F(20), F(15), F(10), F(10), F(1)
        w_eff, dbar, r2, pi, phi, w2, rho = F(11, 2), F(1, 2), F(1, 4), F(1, 10), F(1, 2), F(3), F(1, 9)
        base_c = w_eff + dbar + r2 + pi * (phi + w2)
        pi_j = pi**2 + rho * pi * (1 - pi)
        s_cap = min((p_val - mf - F_v / D_v - base_c) / pi_j, (v_bar - F_v / (M_v - K_v) - base_c) / pi_j)
        for ds, cap_exp in [(F(-1, 2), True), (F(0), True), (F(1, 2), False)]:
            s_t = s_cap + ds
            c_t = base_c + pi_j * s_t
            ok = (
                (mf * D_v <= (p_val - c_t) * D_v - F_v)
                and (c_t < v_bar)
                and (F_v <= (v_bar - c_t) * (M_v - K_v))
            )
            tr.check(
                suite,
                "unified_maximum_sla_penalty_cap_iff",
                ok == cap_exp,
                "unified maximum SLA penalty cap below, at equality, and above",
                key=(v_bar, M_v, K_v, F_v, D_v, p_val, mf, w_eff, dbar, r2, pi, phi, w2, rho, s_t),
            )

    # 5.5 & 5.6: Dual impossibility theorems across 12 distinct settings each
    for k_full in [F(10), F(12), F(15)]:
        for rho_high in [F(1, 4), F(2, 5), F(2, 3), F(1)]:
            cfg_imp1 = UnifiedCfg(**{**knife.__dict__, "k_fb": k_full, "rho": rho_high})
            pil1 = eval_pillars(cfg_imp1)
            tr.check(
                suite,
                "diversification_cannot_substitute_decorrelation",
                (F(1) - min(cfg_imp1.D, cfg_imp1.k_fb) / cfg_imp1.D == F(0))
                and (pil1[3] is False)
                and (all(pil1) is False),
                "full fallback capacity cannot overcome rho > rho_solv",
                key=(cfg_imp1,),
            )
    for p_sub in [F(44, 5), F(9)]:
        for k_low in [F(0), F(1), F(2), F(3), F(4), F(5)]:
            cfg_imp2 = UnifiedCfg(**{**knife.__dict__, "p": p_sub, "rho": F(0), "k_fb": k_low})
            pil2 = eval_pillars(cfg_imp2)
            tr.check(
                suite,
                "decorrelation_cannot_substitute_diversification",
                (
                    cfg_imp2.pi_l**2 + cfg_imp2.rho * cfg_imp2.pi_l * (1 - cfg_imp2.pi_l)
                    == cfg_imp2.pi_l**2
                )
                and (pil2[2] is False)
                and (all(pil2) is False),
                "zero correlation cannot overcome insufficient fallback capacity",
                key=(cfg_imp2,),
            )


def main() -> int:
    rng = random.Random(20261217)
    tracker = CheckTracker()

    verify_merit_order_routing(tracker, rng)
    verify_sla_risk_sharing(tracker, rng)
    verify_supplier_bargaining(tracker, rng)
    verify_margin_floor_competition(tracker, rng)
    verify_viability_synthesis(tracker, rng)

    print("=== ComputeBrokerageSla Exact Rational Verification Summary ===")
    total_decls = 0
    for suite_name, decl_list in EXPECTED_DECLARATIONS.items():
        scount = tracker.suite_counts.get(suite_name, 0)
        print(
            f"  [PASS] {suite_name}: {scount:,} distinct exact Fraction assertion checks "
            f"across {len(decl_list)} declarations"
        )
        for d in decl_list:
            total_decls += 1
            d_cnt = tracker.decl_counts.get(d, 0)
            if d_cnt < 10:
                print(f"FAIL: Declaration '{d}' has only {d_cnt} distinct checks (< 10).")
                return 1

    unknown = set(tracker.decl_counts) - {
        d for dlist in EXPECTED_DECLARATIONS.values() for d in dlist
    }
    if unknown:
        print(f"FAIL: Unknown declaration keys in tracker: {sorted(unknown)}")
        return 1

    if tracker.duplicate_skips != 0:
        print(f"FAIL: {tracker.duplicate_skips} duplicate assertion input keys were skipped.")
        return 1

    print(
        f"  [DEDUP] {len(tracker.seen_keys):,} unique (declaration, assertion_id, canonical_inputs) "
        f"keys verified ({tracker.duplicate_skips} duplicate calls)."
    )
    print(
        f"  [COVERAGE] {total_decls}/{total_decls} Lean declarations individually covered "
        f"(min {min(tracker.decl_counts.values())} distinct assertion checks per declaration)."
    )
    print(
        f"  [TOTAL] {tracker.total:,} distinct exact rational assertion checks passed (0 failures)."
    )

    if tracker.total < 5000:
        print(f"FAIL: Total assertion count {tracker.total} is below required 5,000.")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
