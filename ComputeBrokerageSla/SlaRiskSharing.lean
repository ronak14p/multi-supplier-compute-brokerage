import ComputeBrokerageSla.MeritOrderRouting

namespace ComputeBrokerageSla

/-!
# SLA Penalty Risk-Sharing, Multi-Homing Failover, and Supplier Moral Hazard

This module formalizes contract design and reliability risk management for a GPU compute broker:
1. Warm-standby multi-homing failover versus downstream SLA credit refunds,
2. Exact parameter frontiers separating self-insurable, failover-rescued, and uninsurable SLAs,
3. `k`-layer backup redundancy tail-risk compression and upstream penalty pass-through,
4. Upstream supplier moral hazard under imperfect breach monitoring and limited liability.
-/

/-- Expected unit cost under a refund-only SLA commitment (no backup reservation). -/
def refundOnlyCost (w₁ π₁ S : ℝ) : ℝ :=
  w₁ + π₁ * S

/-- Expected unit cost under warm-standby multi-homing failover to backup supplier 2. -/
def failoverUnitCost (w₁ r₂ π₁ φ w₂ π₂ S : ℝ) : ℝ :=
  w₁ + r₂ + π₁ * (φ + w₂) + π₁ * π₂ * S

/-- Residual joint SLA breach probability with primary outage `π₁` and `k` independent
warm-standby backups each having outage probability `π_b`. -/
def kBackupResidualBreachProb (π₁ π_b : ℝ) (k : ℕ) : ℝ :=
  π₁ * π_b ^ k

/-- Total expected standby reservation plus residual SLA breach cost across `k` backups. -/
def kBackupStandbyCost (w₁ r_b π₁ π_b S : ℝ) (k : ℕ) : ℝ :=
  w₁ + (k : ℝ) * r_b + kBackupResidualBreachProb π₁ π_b k * S

/-- Environment for upstream supplier moral hazard with imperfect breach telemetry. -/
structure MoralHazardEnv where
  c₀ : ℝ
  c_e : ℝ
  π_L : ℝ
  π_H : ℝ
  q_d : ℝ
  α_fp : ℝ

/-- Verifiable breach signal probability given true detection rate `q_d`,
false-positive rate `α_fp`, and true outage rate `π`. -/
def breachSignalProb (q_d α_fp π : ℝ) : ℝ :=
  q_d * π + α_fp * (1 - π)

/-- Upstream supplier expected net utility under base payment `w`, breach slash `τ`,
operating floor `c₀`, effort cost, and verifiable breach probability. -/
def supplierExpectedUtility (w τ c₀ effortCost signalProb : ℝ) : ℝ :=
  w - signalProb * τ - c₀ - effortCost

/-- Weak incentive-compatibility condition for high uptime effort (`e = 1` over `e = 0`),
with standard principal-favorable tie-breaking (`e = 1` chosen at indifference). -/
def IsMoralHazardIC (env : MoralHazardEnv) (w τ : ℝ) : Prop :=
  supplierExpectedUtility w τ env.c₀ 0 (breachSignalProb env.q_d env.α_fp env.π_H) ≤
    supplierExpectedUtility w τ env.c₀ env.c_e (breachSignalProb env.q_d env.α_fp env.π_L)

/-- Upstream limited-liability constraint: non-negative clawback and ex-post transfer covering `c₀`. -/
def IsLimitedLiability (c₀ w τ : ℝ) : Prop :=
  0 ≤ τ ∧ c₀ ≤ w - τ

/-- Minimum SLA clawback required to satisfy weak moral-hazard incentive compatibility. -/
noncomputable def icClawbackThreshold (env : MoralHazardEnv) : ℝ :=
  env.c_e / ((env.q_d - env.α_fp) * (env.π_H - env.π_L))

/-- Limited-liability moral-hazard agency rent above first-best cost `c₀ + c_e`
(non-negative whenever `c_e ≥ 0` and `P_H ≤ 1`; strictly positive iff `c_e > 0` and `P_H < 1`). -/
noncomputable def moralHazardAgencyRent (env : MoralHazardEnv) : ℝ :=
  env.c_e * (1 - breachSignalProb env.q_d env.α_fp env.π_H) /
    ((env.q_d - env.α_fp) * (env.π_H - env.π_L))

/-- Minimum expected wholesale transfer implementing high effort under weak IC (tie-broken
toward `e = 1`) and limited liability. -/
noncomputable def minHighEffortTransfer (env : MoralHazardEnv) : ℝ :=
  env.c₀ + env.c_e + moralHazardAgencyRent env

/-- **Theorem 2.1 (Multi-Homing Failover vs. SLA Credit Refund Threshold):**
Warm-standby failover weakly dominates naked SLA credit refunds if and only if avoided
expected net penalty `π₁ * ((1 - π₂) * S - (φ + w₂))` covers standby reservation fee `r₂`. -/
theorem failover_dominates_refund_iff (w₁ r₂ π₁ φ w₂ π₂ S : ℝ) :
    failoverUnitCost w₁ r₂ π₁ φ w₂ π₂ S ≤ refundOnlyCost w₁ π₁ S ↔
      r₂ ≤ π₁ * ((1 - π₂) * S - (φ + w₂)) := by
  unfold failoverUnitCost refundOnlyCost
  constructor <;> intro h <;> linarith

/-- **Theorem 2.2 (Critical SLA Penalty Floor for Multi-Homing Viability):**
Whenever net backup recovery gain `(1 - π₂) * S - (φ + w₂)` is non-positive and reservation
fee `r₂ > 0`, warm-standby failover is strictly dominated by refund-only SLA credits across
every primary outage rate `π₁ ≥ 0`. -/
theorem failover_strictly_dominated_below_critical_penalty
    (w₁ r₂ π₁ φ w₂ π₂ S : ℝ)
    (hpen : (1 - π₂) * S ≤ φ + w₂) (hπ₁ : 0 ≤ π₁) (hr₂ : 0 < r₂) :
    refundOnlyCost w₁ π₁ S < failoverUnitCost w₁ r₂ π₁ φ w₂ π₂ S := by
  unfold refundOnlyCost failoverUnitCost
  have hnonpos : π₁ * ((1 - π₂) * S - (φ + w₂)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hπ₁ (by linarith)
  linarith

/-- **Theorem 2.3 (Exact Failover Switching-Cost Threshold):**
For positive primary outage probability `π₁ > 0`, warm-standby failover beats SLA credit
refunds if and only if migration switching overhead `φ` lies at or below
`(1 - π₂) * S - w₂ - r₂ / π₁`. -/
theorem failover_migration_cost_threshold_iff (w₁ r₂ π₁ φ w₂ π₂ S : ℝ)
    (hπ₁ : 0 < π₁) :
    failoverUnitCost w₁ r₂ π₁ φ w₂ π₂ S ≤ refundOnlyCost w₁ π₁ S ↔
      φ ≤ (1 - π₂) * S - w₂ - r₂ / π₁ := by
  rw [failover_dominates_refund_iff]
  constructor
  · intro h
    have hdiv : r₂ / π₁ ≤ (1 - π₂) * S - (φ + w₂) := (div_le_iff₀' hπ₁).mpr h
    linarith
  · intro h
    have hdiv : r₂ / π₁ ≤ (1 - π₂) * S - (φ + w₂) := by linarith
    exact (div_le_iff₀' hπ₁).mp hdiv

/-- **Theorem 2.4 (Characterization of the Failover-Rescue Insurability Regime):**
At retail price ceiling `pBar`, an SLA commitment with penalty `S > 0` fails under naked
credit refunds (`pBar < refundOnlyCost`) yet succeeds under multi-homing failover
(`failoverUnitCost ≤ pBar`) if and only if primary outage rate `π₁` lies in the exact
rescue interval `((pBar - w₁) / S, (pBar - w₁ - r₂) / (φ + w₂ + π₂ * S)]`. -/
theorem failover_rescue_insurability_regime_iff
    (pBar w₁ r₂ π₁ φ w₂ π₂ S : ℝ)
    (hS : 0 < S) (hbackup : 0 < φ + w₂ + π₂ * S) :
    (pBar < refundOnlyCost w₁ π₁ S ∧
      failoverUnitCost w₁ r₂ π₁ φ w₂ π₂ S ≤ pBar) ↔
    ((pBar - w₁) / S < π₁ ∧
      π₁ ≤ (pBar - w₁ - r₂) / (φ + w₂ + π₂ * S)) := by
  unfold refundOnlyCost failoverUnitCost
  rw [div_lt_iff₀ hS, le_div_iff₀ hbackup]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- **Theorem 2.5 (Exact Uninsurable SLA Failure Regime):**
An SLA contract `(pBar, S)` is uninsurable under *both* credit refunds and multi-homing
failover if and only if retail spread `pBar - w₁` falls strictly below both `π₁ * S` and
`r₂ + π₁ * (φ + w₂ + π₂ * S)`. -/
theorem uninsurable_sla_regime_iff (pBar w₁ r₂ π₁ φ w₂ π₂ S : ℝ) :
    (pBar < refundOnlyCost w₁ π₁ S ∧
      pBar < failoverUnitCost w₁ r₂ π₁ φ w₂ π₂ S) ↔
    (pBar - w₁ < π₁ * S ∧ pBar - w₁ < r₂ + π₁ * (φ + w₂ + π₂ * S)) := by
  unfold refundOnlyCost failoverUnitCost
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- **Theorem 2.6 (`k`-Standby Exponential Tail Compression and Marginal Backup Layer Rule):**
For `0 < π₁` and `0 < π_b < 1`, adding a `(k + 1)`-th independent warm-standby backup strictly
compresses residual SLA breach probability, and lowers total expected standby + breach cost
if and only if incremental standby fee satisfies `r_b ≤ π₁ * π_b ^ k * (1 - π_b) * S`. -/
theorem multi_backup_tail_compression_and_marginal_layer
    (w₁ r_b π₁ π_b S : ℝ) (k : ℕ)
    (hπ₁ : 0 < π₁) (hπb0 : 0 < π_b) (hπb1 : π_b < 1) :
    kBackupResidualBreachProb π₁ π_b (k + 1) < kBackupResidualBreachProb π₁ π_b k ∧
      (kBackupStandbyCost w₁ r_b π₁ π_b S (k + 1) ≤
        kBackupStandbyCost w₁ r_b π₁ π_b S k ↔
          r_b ≤ π₁ * π_b ^ k * (1 - π_b) * S) := by
  unfold kBackupStandbyCost kBackupResidualBreachProb
  have hpow_pos : 0 < π_b ^ k := pow_pos hπb0 k
  have hterm_pos : 0 < π₁ * π_b ^ k := mul_pos hπ₁ hpow_pos
  have hstep : π₁ * π_b ^ (k + 1) < π₁ * π_b ^ k := by
    rw [pow_succ, ← mul_assoc]
    exact mul_lt_of_lt_one_right hterm_pos hπb1
  refine ⟨hstep, ?_⟩
  push_cast
  have hdiff :
      (w₁ + ((k : ℝ) + 1) * r_b + π₁ * π_b ^ (k + 1) * S) -
        (w₁ + (k : ℝ) * r_b + π₁ * π_b ^ k * S) =
      r_b - π₁ * π_b ^ k * (1 - π_b) * S := by
    rw [pow_succ]
    ring
  constructor <;> intro h <;> linarith

/-- **Theorem 2.7 (Upstream SLA Liability Pass-Through and Local Remediation Gain):**
When an upstream supplier can remediate its own outage locally at unit cost `L_sup < S`
instead of letting the outage cascade into downstream SLA penalty `S > 0`, passing liability
share `θ ∈ [0, 1]` to the supplier induces local remediation iff `L_sup / S ≤ θ`, strictly
increasing joint broker–supplier surplus by `π₁ * (S - L_sup) > 0`. -/
theorem upstream_sla_passthrough_remediation_gain
    (p w₁ π₁ S L_sup θ : ℝ)
    (hπ₁ : 0 < π₁) (hS : 0 < S) (hL : L_sup < S) :
    (L_sup ≤ θ * S ↔ L_sup / S ≤ θ) ∧
      0 < ((p - π₁ * L_sup) - (p - π₁ * S)) ∧
      ((p - w₁ - π₁ * (1 - θ) * S) + (w₁ - π₁ * L_sup)) -
        ((p - w₁ - π₁ * (1 - θ) * S) + (w₁ - π₁ * θ * S)) =
        π₁ * (θ * S - L_sup) := by
  rw [div_le_iff₀ hS]
  have hgain : 0 < (p - π₁ * L_sup) - (p - π₁ * S) := by
    have h1 : 0 < π₁ * (S - L_sup) := mul_pos hπ₁ (sub_pos.mpr hL)
    linarith
  exact ⟨Iff.rfl, hgain, by ring⟩

/-- **Theorem 2.8 (Imperfect-Monitoring Moral-Hazard Incentive-Compatibility Threshold):**
Under informative breach telemetry (`α_fp < q_d`) and positive effort reliability gain
(`π_L < π_H`), the supplier chooses high uptime effort if and only if the SLA clawback
meets `icClawbackThreshold env`. -/
theorem moral_hazard_ic_threshold_iff (env : MoralHazardEnv) (w τ : ℝ)
    (hinfo : env.α_fp < env.q_d) (hπ : env.π_L < env.π_H) :
    IsMoralHazardIC env w τ ↔ icClawbackThreshold env ≤ τ := by
  unfold IsMoralHazardIC supplierExpectedUtility breachSignalProb icClawbackThreshold
  have hdenom : 0 < (env.q_d - env.α_fp) * (env.π_H - env.π_L) :=
    mul_pos (sub_pos.mpr hinfo) (sub_pos.mpr hπ)
  rw [div_le_iff₀ hdenom]
  have hdiff :
      (w - (env.q_d * env.π_L + env.α_fp * (1 - env.π_L)) * τ - env.c₀ - env.c_e) -
        (w - (env.q_d * env.π_H + env.α_fp * (1 - env.π_H)) * τ - env.c₀ - 0) =
      τ * ((env.q_d - env.α_fp) * (env.π_H - env.π_L)) - env.c_e := by
    ring
  constructor <;> intro h <;> linarith

/-- **Theorem 2.9 (Optimal Limited-Liability Moral-Hazard Contract and Agency Rent):**
Among all contracts `(w, τ)` satisfying Incentive Compatibility and Limited Liability,
the binding contract `τStar = icClawbackThreshold env`, `wStar = c₀ + τStar` is feasible,
automatically satisfies supplier Individual Rationality (`0 ≤ utility`), and globally minimizes
the broker's expected wholesale transfer at `minHighEffortTransfer env`. -/
theorem moral_hazard_optimal_ll_contract (env : MoralHazardEnv)
    (hce : 0 ≤ env.c_e)
    (hπL : 0 ≤ env.π_L) (hπ : env.π_L < env.π_H) (hπH : env.π_H ≤ 1)
    (hinfo : env.α_fp < env.q_d) (hqd : env.q_d ≤ 1) :
    let τStar := icClawbackThreshold env
    let wStar := env.c₀ + τStar
    let P_L := breachSignalProb env.q_d env.α_fp env.π_L
    IsMoralHazardIC env wStar τStar ∧
    IsLimitedLiability env.c₀ wStar τStar ∧
    0 ≤ supplierExpectedUtility wStar τStar env.c₀ env.c_e P_L ∧
    wStar - P_L * τStar = minHighEffortTransfer env ∧
    ∀ w τ : ℝ, IsMoralHazardIC env w τ → IsLimitedLiability env.c₀ w τ →
      minHighEffortTransfer env ≤ w - P_L * τ := by
  dsimp only
  have hdenom : 0 < (env.q_d - env.α_fp) * (env.π_H - env.π_L) :=
    mul_pos (sub_pos.mpr hinfo) (sub_pos.mpr hπ)
  have hτ_nonneg : 0 ≤ icClawbackThreshold env :=
    div_nonneg hce hdenom.le
  have hic_star : IsMoralHazardIC env (env.c₀ + icClawbackThreshold env)
      (icClawbackThreshold env) :=
    (moral_hazard_ic_threshold_iff env (env.c₀ + icClawbackThreshold env)
      (icClawbackThreshold env) hinfo hπ).mpr le_rfl
  have hll_star : IsLimitedLiability env.c₀ (env.c₀ + icClawbackThreshold env)
      (icClawbackThreshold env) :=
    ⟨hτ_nonneg, by linarith⟩
  have hPH_le_one : breachSignalProb env.q_d env.α_fp env.π_H ≤ 1 := by
    unfold breachSignalProb
    have h1 : env.q_d * env.π_H ≤ 1 * env.π_H :=
      mul_le_mul_of_nonneg_right hqd (le_trans hπL hπ.le)
    have h2 : env.α_fp * (1 - env.π_H) ≤ 1 * (1 - env.π_H) :=
      mul_le_mul_of_nonneg_right (le_trans hinfo.le hqd) (by linarith)
    linarith
  have hPL_le_one : breachSignalProb env.q_d env.α_fp env.π_L ≤ 1 := by
    unfold breachSignalProb
    have h1 : env.q_d * env.π_L ≤ 1 * env.π_L :=
      mul_le_mul_of_nonneg_right hqd hπL
    have h2 : env.α_fp * (1 - env.π_L) ≤ 1 * (1 - env.π_L) :=
      mul_le_mul_of_nonneg_right (le_trans hinfo.le hqd) (by linarith)
    linarith
  have hrent_nonneg : 0 ≤ moralHazardAgencyRent env := by
    unfold moralHazardAgencyRent
    exact div_nonneg (mul_nonneg hce (by linarith)) hdenom.le
  have hutil_eq :
      supplierExpectedUtility (env.c₀ + icClawbackThreshold env) (icClawbackThreshold env)
        env.c₀ env.c_e (breachSignalProb env.q_d env.α_fp env.π_L) =
      moralHazardAgencyRent env := by
    have hne1 : env.q_d - env.α_fp ≠ 0 := (sub_pos.mpr hinfo).ne'
    have hne2 : env.π_H - env.π_L ≠ 0 := (sub_pos.mpr hπ).ne'
    unfold supplierExpectedUtility icClawbackThreshold moralHazardAgencyRent breachSignalProb
    field_simp [hne1, hne2]
    ring
  have htrans_eq :
      (env.c₀ + icClawbackThreshold env) -
        breachSignalProb env.q_d env.α_fp env.π_L * icClawbackThreshold env =
      minHighEffortTransfer env := by
    unfold minHighEffortTransfer
    unfold supplierExpectedUtility at hutil_eq
    linarith
  refine ⟨hic_star, hll_star, ?_, htrans_eq, ?_⟩
  · rw [hutil_eq]
    exact hrent_nonneg
  · intro w τ hic hll
    have hτ_ge : icClawbackThreshold env ≤ τ :=
      (moral_hazard_ic_threshold_iff env w τ hinfo hπ).mp hic
    have hw_ge : env.c₀ + τ ≤ w := by linarith [hll.2]
    have h1mPL : 0 ≤ 1 - breachSignalProb env.q_d env.α_fp env.π_L := by linarith
    have hstep1 :
        (env.c₀ + icClawbackThreshold env) -
          breachSignalProb env.q_d env.α_fp env.π_L * icClawbackThreshold env ≤
        (env.c₀ + τ) - breachSignalProb env.q_d env.α_fp env.π_L * τ := by
      have hmul :
          (1 - breachSignalProb env.q_d env.α_fp env.π_L) * icClawbackThreshold env ≤
            (1 - breachSignalProb env.q_d env.α_fp env.π_L) * τ :=
        mul_le_mul_of_nonneg_left hτ_ge h1mPL
      linarith
    linarith

/-- **Theorem 2.10 (Detection Sensitivity Strictly Compresses Agency Rent under Positive Effort Cost):**
For positive effort cost (`0 < c_e`) and `π_L < π_H`, improving breach-detection sensitivity
(`q₁ < q₂`, with `α_fp < q₁ ≤ 1`) strictly reduces both the required SLA clawback slash and
the supplier's limited-liability agency rent. -/
theorem moral_hazard_rent_decreasing_in_detection
    (c₀ c_e π_L π_H α_fp q₁ q₂ : ℝ)
    (hce : 0 < c_e) (hπ : π_L < π_H)
    (hinfo₁ : α_fp < q₁) (hq : q₁ < q₂) (hq₂ : q₂ ≤ 1) :
    let env₁ : MoralHazardEnv := ⟨c₀, c_e, π_L, π_H, q₁, α_fp⟩
    let env₂ : MoralHazardEnv := ⟨c₀, c_e, π_L, π_H, q₂, α_fp⟩
    icClawbackThreshold env₂ < icClawbackThreshold env₁ ∧
      moralHazardAgencyRent env₂ < moralHazardAgencyRent env₁ := by
  dsimp only
  unfold icClawbackThreshold moralHazardAgencyRent breachSignalProb
  dsimp only
  have hΔπ : 0 < π_H - π_L := sub_pos.mpr hπ
  have hd₁ : 0 < (q₁ - α_fp) * (π_H - π_L) := mul_pos (sub_pos.mpr hinfo₁) hΔπ
  have hd₂ : 0 < (q₂ - α_fp) * (π_H - π_L) :=
    mul_pos (sub_pos.mpr (lt_trans hinfo₁ hq)) hΔπ
  have hα_lt_one : α_fp < 1 := lt_of_lt_of_le (lt_trans hinfo₁ hq) hq₂
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ hd₂ hd₁]
    have hdiff :
        c_e * ((q₂ - α_fp) * (π_H - π_L)) - c_e * ((q₁ - α_fp) * (π_H - π_L)) =
          c_e * (q₂ - q₁) * (π_H - π_L) := by ring
    have hpos : 0 < c_e * (q₂ - q₁) * (π_H - π_L) :=
      mul_pos (mul_pos hce (sub_pos.mpr hq)) hΔπ
    linarith
  · rw [div_lt_div_iff₀ hd₂ hd₁]
    have hdiff :
        c_e * (1 - (q₁ * π_H + α_fp * (1 - π_H))) * ((q₂ - α_fp) * (π_H - π_L)) -
          c_e * (1 - (q₂ * π_H + α_fp * (1 - π_H))) * ((q₁ - α_fp) * (π_H - π_L)) =
        c_e * (1 - α_fp) * (q₂ - q₁) * (π_H - π_L) := by
      ring
    have hpos : 0 < c_e * (1 - α_fp) * (q₂ - q₁) * (π_H - π_L) :=
      mul_pos (mul_pos (mul_pos hce (sub_pos.mpr hα_lt_one)) (sub_pos.mpr hq)) hΔπ
    linarith

/-- **Theorem 2.11 (False-Positive Noise Strictly Inflates Agency Rent under Positive Effort Cost):**
For positive effort cost (`0 < c_e`), `π_L < π_H`, and imperfect breach detection (`q_d < 1`),
higher false-positive attribution noise (`α₁ < α₂ < q_d`) strictly and nonlinearly inflates both
the required SLA clawback slash and the supplier's limited-liability agency rent. -/
theorem moral_hazard_rent_increasing_in_false_positives
    (c₀ c_e π_L π_H q_d α₁ α₂ : ℝ)
    (hce : 0 < c_e) (hπ : π_L < π_H)
    (hα : α₁ < α₂) (hinfo₂ : α₂ < q_d) (hqd : q_d < 1) :
    let env₁ : MoralHazardEnv := ⟨c₀, c_e, π_L, π_H, q_d, α₁⟩
    let env₂ : MoralHazardEnv := ⟨c₀, c_e, π_L, π_H, q_d, α₂⟩
    icClawbackThreshold env₁ < icClawbackThreshold env₂ ∧
      moralHazardAgencyRent env₁ < moralHazardAgencyRent env₂ := by
  dsimp only
  unfold icClawbackThreshold moralHazardAgencyRent breachSignalProb
  dsimp only
  have hΔπ : 0 < π_H - π_L := sub_pos.mpr hπ
  have hd₁ : 0 < (q_d - α₁) * (π_H - π_L) :=
    mul_pos (sub_pos.mpr (lt_trans hα hinfo₂)) hΔπ
  have hd₂ : 0 < (q_d - α₂) * (π_H - π_L) :=
    mul_pos (sub_pos.mpr hinfo₂) hΔπ
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ hd₁ hd₂]
    have hdiff :
        c_e * ((q_d - α₁) * (π_H - π_L)) - c_e * ((q_d - α₂) * (π_H - π_L)) =
          c_e * (α₂ - α₁) * (π_H - π_L) := by ring
    have hpos : 0 < c_e * (α₂ - α₁) * (π_H - π_L) :=
      mul_pos (mul_pos hce (sub_pos.mpr hα)) hΔπ
    linarith
  · rw [div_lt_div_iff₀ hd₁ hd₂]
    have hdiff :
        c_e * (1 - (q_d * π_H + α₂ * (1 - π_H))) * ((q_d - α₁) * (π_H - π_L)) -
          c_e * (1 - (q_d * π_H + α₁ * (1 - π_H))) * ((q_d - α₂) * (π_H - π_L)) =
        c_e * (1 - q_d) * (α₂ - α₁) * (π_H - π_L) := by
      ring
    have hpos : 0 < c_e * (1 - q_d) * (α₂ - α₁) * (π_H - π_L) :=
      mul_pos (mul_pos (mul_pos hce (sub_pos.mpr hqd)) (sub_pos.mpr hα)) hΔπ
    linarith

/-- **Theorem 2.12 (High-Effort Procurement Cost vs. Low-Effort Cost Benchmark):**
Comparing `minHighEffortTransfer env + π_L * S` against the low-effort cost benchmark
`c₀ + π_H * S` (which represents behavioral shirking acceptance when `0 < c_e`, and a
hypothetical no-effort cost benchmark at `c_e = 0` where `(c₀, 0)` already implements high
effort under tie-breaking), high-effort procurement is strictly cheaper if and only if
avoided SLA penalty `(π_H - π_L) * S` exceeds effort cost plus agency rent. -/
theorem broker_induces_high_effort_iff (env : MoralHazardEnv) (S : ℝ) :
    minHighEffortTransfer env + env.π_L * S < env.c₀ + env.π_H * S ↔
      env.c_e + moralHazardAgencyRent env < (env.π_H - env.π_L) * S := by
  unfold minHighEffortTransfer
  constructor <;> intro h <;> linarith

/-- **Theorem 2.13 (Viable SLA Penalty Window under Moral Hazard and Retail Ceiling):**
For `0 < π_L < π_H`, `minHighEffortTransfer env + π_L * S` simultaneously (i) lies strictly
below the low-effort cost benchmark `c₀ + π_H * S` (strictly dominating shirking acceptance
when `0 < c_e`) and (ii) yields non-negative expected broker margin below `pBar` if and only if
`S` lies in `((c_e + moralHazardAgencyRent) / (π_H - π_L), (pBar - minHighEffortTransfer) / π_L]`. -/
theorem moral_hazard_viable_sla_penalty_window_iff
    (env : MoralHazardEnv) (pBar S : ℝ)
    (hπL : 0 < env.π_L) (hπ : env.π_L < env.π_H) :
    (minHighEffortTransfer env + env.π_L * S < env.c₀ + env.π_H * S ∧
      minHighEffortTransfer env + env.π_L * S ≤ pBar) ↔
    ((env.c_e + moralHazardAgencyRent env) / (env.π_H - env.π_L) < S ∧
      S ≤ (pBar - minHighEffortTransfer env) / env.π_L) := by
  rw [broker_induces_high_effort_iff]
  have hΔπ : 0 < env.π_H - env.π_L := sub_pos.mpr hπ
  rw [div_lt_iff₀ hΔπ, le_div_iff₀' hπL]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

end ComputeBrokerageSla
