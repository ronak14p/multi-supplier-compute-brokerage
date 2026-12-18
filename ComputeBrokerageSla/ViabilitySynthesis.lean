import ComputeBrokerageSla.MeritOrderRouting
import ComputeBrokerageSla.SlaRiskSharing
import ComputeBrokerageSla.SupplierBargaining
import ComputeBrokerageSla.MarginFloorCompetition

namespace ComputeBrokerageSla

/-!
# Unified Multi-Sourcing Brokerage Viability Synthesis

This module synthesizes multi-supplier merit-order shock feasibility, moral-hazard
limited-liability contracting, strategic supplier hold-up bargaining, and intermediate-regime
correlated-outage competitive margin-floor solvency into a modular four-pillar viability
frontier. Note that `IsGloballyViableBrokerage` evaluates a conjunction of four stress tests
across these sub-models (without constructing a single joint multi-stage game or equating the
fixed moral-hazard transfer with the renegotiated hold-up price). Constructive rational
witnesses establish strict interior feasibility across all constraints, non-redundancy of each
individual pillar, complete `2^4 = 16` Boolean independence, and simultaneous knife-edge equality.
-/

/-- Complete strategic and operational specification of a multi-sourced GPU compute broker. -/
structure UnifiedBrokerageConfig where
  D : ℝ
  p : ℝ
  mFloor : ℝ
  F : ℝ
  S : ℝ
  mh : MoralHazardEnv
  w_offer : ℝ
  τ_offer : ℝ
  δBar : ℝ
  r₂ : ℝ
  φ : ℝ
  w₂ : ℝ
  ρ : ℝ
  K_fb : ℝ
  c_fb : ℝ
  β : ℝ
  vBar : ℝ
  M : ℝ
  K : ℝ

/-- Effective expected wholesale unit transfer paid to primary supplier under high effort. -/
def effectivePrimaryTransfer (cfg : UnifiedBrokerageConfig) : ℝ :=
  cfg.w_offer - breachSignalProb cfg.mh.q_d cfg.mh.α_fp cfg.mh.π_L * cfg.τ_offer

/-- Effective correlated dual-homing unit cost under worst-case wholesale shock `δBar`. -/
def systemCorrelatedUnitCost (cfg : UnifiedBrokerageConfig) : ℝ :=
  correlatedFailoverUnitCost (effectivePrimaryTransfer cfg)
    cfg.δBar cfg.r₂ cfg.mh.π_L cfg.φ cfg.w₂ cfg.ρ cfg.S

/-- Pillar 1: Shock-robust dynamic margin-floor viability under worst-case wholesale surge. -/
def Pillar1DynamicMarginViable (cfg : UnifiedBrokerageConfig) : Prop :=
  cfg.mFloor * cfg.D ≤ (cfg.p - systemCorrelatedUnitCost cfg) * cfg.D - cfg.F

/-- Pillar 2: Upstream supplier moral-hazard incentive compatibility and limited liability. -/
def Pillar2MoralHazardViable (cfg : UnifiedBrokerageConfig) : Prop :=
  IsMoralHazardIC cfg.mh cfg.w_offer cfg.τ_offer ∧
    IsLimitedLiability cfg.mh.c₀ cfg.w_offer cfg.τ_offer

/-- Pillar 3: Strategic supplier–broker hold-up schedule check at dynamic margin floor `mFloor`.
Note: Pillar 3 compares the `bargainedWholesalePrice` schedule (the ex-ante expected wholesale
price under accepted random-proposer offers, or deterministic positive-surplus Nash price) against
`mFloor`; it does not test realization-by-realization random-proposer offer outcomes or bilateral
spot participation `(p - c₀) * D ≥ d_brk` (which holds whenever `c₀ ≤ c_fb < p + S` and `0 ≤ K_fb`). -/
def Pillar3HoldUpViable (cfg : UnifiedBrokerageConfig) : Prop :=
  cfg.mFloor * cfg.D ≤
    (cfg.p - bargainedWholesalePrice cfg.p cfg.S cfg.mh.c₀ cfg.c_fb cfg.β
      (bottleneckShare cfg.D cfg.K_fb)) * cfg.D - cfg.F

/-- Pillar 4: Zero-switching-cost intermediate-capacity (`M / 2 < K < M`, active market
`systemCorrelatedUnitCost < vBar`) Bertrand-Edgeworth mixed-equilibrium solvency. -/
def Pillar4CompetitiveSolvent (cfg : UnifiedBrokerageConfig) : Prop :=
  cfg.M / 2 < cfg.K ∧
    cfg.K < cfg.M ∧
    systemCorrelatedUnitCost cfg < cfg.vBar ∧
    cfg.F ≤ mixedEquilibriumProfit cfg.vBar cfg.M cfg.K (systemCorrelatedUnitCost cfg)

/-- Four-pillar stress-test conjunction across shock routing, moral hazard, bilateral
supplier hold-up, and intermediate-regime competitive solvency. -/
def IsGloballyViableBrokerage (cfg : UnifiedBrokerageConfig) : Prop :=
  Pillar1DynamicMarginViable cfg ∧
    Pillar2MoralHazardViable cfg ∧
    Pillar3HoldUpViable cfg ∧
    Pillar4CompetitiveSolvent cfg

/-- **Theorem 5.1 (Master Necessary-and-Sufficient Four-Pillar Viability Frontier):**
In the intermediate-capacity market regime (`M / 2 < K < M`) with positive fixed overhead
`F > 0`, a multi-sourced compute brokerage configuration satisfies the modular four-pillar
viability conjunction if and only if its contract, fallback, and correlation parameters
simultaneously lie inside four closed-form algebraic thresholds (note that Pillar 3 tests
the `bargainedWholesalePrice` schedule against `mFloor`; feasible spot bilateral
participation `(p - c₀) * D ≥ d_brk` holds under `c₀ ≤ c_fb < p + S` with `0 ≤ K_fb`). -/
theorem master_four_pillar_viability_iff (cfg : UnifiedBrokerageConfig)
    (hD : 0 < cfg.D)
    (hF : 0 < cfg.F)
    (hinfo : cfg.mh.α_fp < cfg.mh.q_d)
    (hπL0 : 0 < cfg.mh.π_L)
    (hπLH : cfg.mh.π_L < cfg.mh.π_H)
    (hπL1 : cfg.mh.π_L < 1)
    (hβ : 0 < cfg.β)
    (hcfb : cfg.c_fb < cfg.p + cfg.S)
    (hlow : cfg.M / 2 < cfg.K)
    (hKM : cfg.K < cfg.M)
    (hS : 0 < cfg.S) :
    IsGloballyViableBrokerage cfg ↔
      (cfg.mFloor + cfg.F / cfg.D + systemCorrelatedUnitCost cfg ≤ cfg.p) ∧
      (icClawbackThreshold cfg.mh ≤ cfg.τ_offer ∧
        0 ≤ cfg.τ_offer ∧ cfg.mh.c₀ + cfg.τ_offer ≤ cfg.w_offer) ∧
      (bottleneckShare cfg.D cfg.K_fb ≤
        safeMarginHoldUpShare cfg.p cfg.S cfg.mh.c₀ cfg.c_fb cfg.F cfg.D cfg.mFloor cfg.β) ∧
      (cfg.ρ ≤
        (cfg.vBar - cfg.F / (cfg.M - cfg.K) - effectivePrimaryTransfer cfg -
          cfg.δBar - cfg.r₂ - cfg.mh.π_L * (cfg.φ + cfg.w₂) - cfg.mh.π_L ^ 2 * cfg.S) /
          (cfg.mh.π_L * (1 - cfg.mh.π_L) * cfg.S)) := by
  unfold IsGloballyViableBrokerage
  have hp1 : Pillar1DynamicMarginViable cfg ↔
      cfg.mFloor + cfg.F / cfg.D + systemCorrelatedUnitCost cfg ≤ cfg.p := by
    unfold Pillar1DynamicMarginViable
    constructor
    · intro h
      have hmul : (cfg.mFloor + cfg.F / cfg.D + systemCorrelatedUnitCost cfg) * cfg.D ≤
          cfg.p * cfg.D := by
        have hexp : (cfg.mFloor + cfg.F / cfg.D + systemCorrelatedUnitCost cfg) * cfg.D =
            cfg.mFloor * cfg.D + cfg.F + systemCorrelatedUnitCost cfg * cfg.D := by
          field_simp [hD.ne']
        linarith
      exact le_of_mul_le_mul_right hmul hD
    · intro h
      have hmul : (cfg.mFloor + cfg.F / cfg.D + systemCorrelatedUnitCost cfg) * cfg.D ≤
          cfg.p * cfg.D :=
        mul_le_mul_of_nonneg_right h hD.le
      have hexp : (cfg.mFloor + cfg.F / cfg.D + systemCorrelatedUnitCost cfg) * cfg.D =
          cfg.mFloor * cfg.D + cfg.F + systemCorrelatedUnitCost cfg * cfg.D := by
        field_simp [hD.ne']
      linarith
  have hp2 : Pillar2MoralHazardViable cfg ↔
      (icClawbackThreshold cfg.mh ≤ cfg.τ_offer ∧
        0 ≤ cfg.τ_offer ∧ cfg.mh.c₀ + cfg.τ_offer ≤ cfg.w_offer) := by
    unfold Pillar2MoralHazardViable IsLimitedLiability
    rw [moral_hazard_ic_threshold_iff cfg.mh cfg.w_offer cfg.τ_offer hinfo hπLH]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by linarith⟩
  have hp3 : Pillar3HoldUpViable cfg ↔
      bottleneckShare cfg.D cfg.K_fb ≤
        safeMarginHoldUpShare cfg.p cfg.S cfg.mh.c₀ cfg.c_fb cfg.F cfg.D cfg.mFloor cfg.β := by
    unfold Pillar3HoldUpViable
    exact margin_floor_safe_concentration_iff cfg.p cfg.S cfg.mh.c₀ cfg.c_fb cfg.F cfg.D
      cfg.mFloor cfg.β (bottleneckShare cfg.D cfg.K_fb) hD hβ hcfb
  have hsolv := (competitive_correlation_solvency_threshold_iff cfg.vBar cfg.M cfg.K cfg.F
    (effectivePrimaryTransfer cfg) cfg.δBar cfg.r₂ cfg.mh.π_L cfg.φ cfg.w₂ cfg.ρ cfg.S
    hlow hKM hF hπL0 hπL1 hS).2
  have hp4 : Pillar4CompetitiveSolvent cfg ↔
      cfg.ρ ≤
        (cfg.vBar - cfg.F / (cfg.M - cfg.K) - effectivePrimaryTransfer cfg -
          cfg.δBar - cfg.r₂ - cfg.mh.π_L * (cfg.φ + cfg.w₂) - cfg.mh.π_L ^ 2 * cfg.S) /
          (cfg.mh.π_L * (1 - cfg.mh.π_L) * cfg.S) := by
    unfold Pillar4CompetitiveSolvent systemCorrelatedUnitCost
    constructor
    · rintro ⟨_, _, hcv, hprof⟩
      exact hsolv.mp ⟨hcv, hprof⟩
    · intro hρ
      have ⟨hcv, hprof⟩ := hsolv.mpr hρ
      exact ⟨hlow, hKM, hcv, hprof⟩
  rw [hp1, hp2, hp3, hp4]

/-- **Theorem 5.2 (The Compute Brokerage SLA Trilemma):**
Within the active intermediate-capacity market regime (`M / 2 < K < M`,
`correlatedFailoverUnitCost ... S₂ < vBar`), raising downstream SLA penalty exposure
(`S₁ < S₂`) while holding prices and upstream capabilities fixed simultaneously
(a) inflates correlated failover cost, (b) strictly lowers the raw algebraic hold-up cutoff
`safeMarginHoldUpShare` (and strictly lowers the physical share cap `min 1 safeMarginHoldUpShare`
whenever the post-increase raw cutoff lies below `1`), and (c) strictly erodes positive
intermediate-regime mixed-equilibrium operating profit. -/
theorem sla_penalty_trilemma_monotone_tightening
    (p vBar M K F D mFloor c₀ c_fb β w δ r₂ π φ w₂ ρ S₁ S₂ : ℝ)
    (hS : S₁ < S₂) (hπ0 : 0 < π) (hπ1 : π < 1) (hρ : 0 ≤ ρ)
    (hβ : 0 < β) (hcfb₁ : c_fb < p + S₁)
    (hnum_pos : 0 < p - mFloor - F / D - c₀ - β * (c_fb - c₀))
    (hlow : M / 2 < K) (hKM : K < M)
    (hcv₂ : correlatedFailoverUnitCost w δ r₂ π φ w₂ ρ S₂ < vBar) :
    0 < 2 * K - M ∧
    correlatedFailoverUnitCost w δ r₂ π φ w₂ ρ S₁ <
      correlatedFailoverUnitCost w δ r₂ π φ w₂ ρ S₂ ∧
    safeMarginHoldUpShare p S₂ c₀ c_fb F D mFloor β <
      safeMarginHoldUpShare p S₁ c₀ c_fb F D mFloor β ∧
    (safeMarginHoldUpShare p S₂ c₀ c_fb F D mFloor β < 1 →
      min 1 (safeMarginHoldUpShare p S₂ c₀ c_fb F D mFloor β) <
        min 1 (safeMarginHoldUpShare p S₁ c₀ c_fb F D mFloor β)) ∧
    0 < mixedEquilibriumProfit vBar M K (correlatedFailoverUnitCost w δ r₂ π φ w₂ ρ S₂) ∧
    mixedEquilibriumProfit vBar M K (correlatedFailoverUnitCost w δ r₂ π φ w₂ ρ S₂) <
      mixedEquilibriumProfit vBar M K (correlatedFailoverUnitCost w δ r₂ π φ w₂ ρ S₁) := by
  have h2KM : 0 < 2 * K - M := by linarith
  have hMK : 0 < M - K := sub_pos.mpr hKM
  have hjoint_pos : 0 < correlatedJointOutageProb π ρ := by
    unfold correlatedJointOutageProb
    have h1 : 0 < π ^ 2 := sq_pos_of_pos hπ0
    have h2 : 0 ≤ ρ * π * (1 - π) :=
      mul_nonneg (mul_nonneg hρ hπ0.le) (sub_nonneg.mpr hπ1.le)
    linarith
  have hcost_lt :
      correlatedFailoverUnitCost w δ r₂ π φ w₂ ρ S₁ <
        correlatedFailoverUnitCost w δ r₂ π φ w₂ ρ S₂ := by
    unfold correlatedFailoverUnitCost
    have hmul : correlatedJointOutageProb π ρ * S₁ < correlatedJointOutageProb π ρ * S₂ :=
      mul_lt_mul_of_pos_left hS hjoint_pos
    linarith
  have hraw_lt :
      safeMarginHoldUpShare p S₂ c₀ c_fb F D mFloor β <
        safeMarginHoldUpShare p S₁ c₀ c_fb F D mFloor β := by
    unfold safeMarginHoldUpShare
    have hd1 : 0 < β * (p + S₁ - c_fb) := mul_pos hβ (sub_pos.mpr hcfb₁)
    have hd2 : 0 < β * (p + S₂ - c_fb) :=
      mul_pos hβ (sub_pos.mpr (lt_trans hcfb₁ (by linarith)))
    rw [div_lt_div_iff₀ hd2 hd1]
    have hdiff :
        (p - mFloor - F / D - c₀ - β * (c_fb - c₀)) * (β * (p + S₂ - c_fb)) -
          (p - mFloor - F / D - c₀ - β * (c_fb - c₀)) * (β * (p + S₁ - c_fb)) =
        (p - mFloor - F / D - c₀ - β * (c_fb - c₀)) * β * (S₂ - S₁) := by
      ring
    have hpos : 0 < (p - mFloor - F / D - c₀ - β * (c_fb - c₀)) * β * (S₂ - S₁) :=
      mul_pos (mul_pos hnum_pos hβ) (sub_pos.mpr hS)
    linarith
  have hphys_lt :
      safeMarginHoldUpShare p S₂ c₀ c_fb F D mFloor β < 1 →
        min 1 (safeMarginHoldUpShare p S₂ c₀ c_fb F D mFloor β) <
          min 1 (safeMarginHoldUpShare p S₁ c₀ c_fb F D mFloor β) := by
    intro hlt1
    rw [min_eq_right hlt1.le]
    exact lt_min hlt1 hraw_lt
  have hprof₂_pos :
      0 < mixedEquilibriumProfit vBar M K (correlatedFailoverUnitCost w δ r₂ π φ w₂ ρ S₂) := by
    unfold mixedEquilibriumProfit
    exact mul_pos (sub_pos.mpr hcv₂) hMK
  refine ⟨h2KM, hcost_lt, hraw_lt, hphys_lt, hprof₂_pos, ?_⟩
  unfold mixedEquilibriumProfit
  have hmul :
      (correlatedFailoverUnitCost w δ r₂ π φ w₂ ρ S₂ -
        correlatedFailoverUnitCost w δ r₂ π φ w₂ ρ S₁) * (M - K) > 0 :=
    mul_pos (sub_pos.mpr hcost_lt) hMK
  nlinarith

/-- **Theorem 5.3 (Exact Minimum Physical Fallback Capacity Reserve for Bargaining Viability):**
For physical incomplete fallback capacity `0 ≤ K_fb ≤ D`, bargained broker profit satisfies
the dynamic margin floor `mFloor` if and only if `D * (1 - safeMarginHoldUpShare) ≤ K_fb`,
which is equivalently non-negative raw cutoff `0 ≤ safeMarginHoldUpShare` together with
truncated physical reserve `max 0 (D * (1 - safeMarginHoldUpShare)) ≤ K_fb`. -/
theorem minimum_fallback_reserve_for_holdup_iff
    (p S_nd c₀ c_fb F D mFloor β K_fb : ℝ)
    (hD : 0 < D) (hK0 : 0 ≤ K_fb) (hKD : K_fb ≤ D)
    (hβ : 0 < β) (hcfb : c_fb < p + S_nd) :
    (mFloor * D ≤
      (p - bargainedWholesalePrice p S_nd c₀ c_fb β (bottleneckShare D K_fb)) * D - F ↔
      D * (1 - safeMarginHoldUpShare p S_nd c₀ c_fb F D mFloor β) ≤ K_fb) ∧
    (D * (1 - safeMarginHoldUpShare p S_nd c₀ c_fb F D mFloor β) ≤ K_fb ↔
      0 ≤ safeMarginHoldUpShare p S_nd c₀ c_fb F D mFloor β ∧
        max 0 (D * (1 - safeMarginHoldUpShare p S_nd c₀ c_fb F D mFloor β)) ≤ K_fb) := by
  set h_raw := safeMarginHoldUpShare p S_nd c₀ c_fb F D mFloor β
  have hiff1 :
      mFloor * D ≤
        (p - bargainedWholesalePrice p S_nd c₀ c_fb β (bottleneckShare D K_fb)) * D - F ↔
        D * (1 - h_raw) ≤ K_fb := by
    rw [margin_floor_safe_concentration_iff p S_nd c₀ c_fb F D mFloor β
      (bottleneckShare D K_fb) hD hβ hcfb]
    unfold bottleneckShare
    rw [min_eq_right hKD]
    constructor
    · intro hh
      have hdiv : 1 - h_raw ≤ K_fb / D := by linarith
      exact (le_div_iff₀' hD).mp hdiv
    · intro hK
      have hdiv : 1 - h_raw ≤ K_fb / D := (le_div_iff₀' hD).mpr hK
      linarith
  refine ⟨hiff1, ?_⟩
  constructor
  · intro hle
    have hle_D : D * (1 - h_raw) ≤ D * 1 := by linarith
    have h1m : 1 - h_raw ≤ 1 := le_of_mul_le_mul_left hle_D hD
    exact ⟨by linarith, max_le hK0 hle⟩
  · rintro ⟨_, hmax⟩
    exact le_trans (le_max_right 0 (D * (1 - h_raw))) hmax

/-- **Theorem 5.4 (Unified Maximum Sustainable SLA Penalty Cap):**
In the zero-switching-cost intermediate-capacity regime (`M / 2 < K < M`) with positive
fixed overhead `F > 0` and `π_joint > 0`, an SLA penalty `S` simultaneously preserves dynamic
margin-floor viability, active-market cost below `vBar`, and intermediate-regime competitive
solvency if and only if `S` does not exceed the minimum of the retail margin cap and the
competitive solvency cap. -/
theorem unified_maximum_sla_penalty_cap_iff
    (p vBar M K F D mFloor w δ r₂ π φ w₂ ρ S : ℝ)
    (hD : 0 < D) (hF : 0 < F) (hlow : M / 2 < K) (hKM : K < M)
    (hjoint : 0 < correlatedJointOutageProb π ρ) :
    let baseCost := w + δ + r₂ + π * (φ + w₂)
    let π_joint := correlatedJointOutageProb π ρ
    0 < 2 * K - M ∧
    ((mFloor * D ≤ (p - correlatedFailoverUnitCost w δ r₂ π φ w₂ ρ S) * D - F ∧
      correlatedFailoverUnitCost w δ r₂ π φ w₂ ρ S < vBar ∧
      F ≤ mixedEquilibriumProfit vBar M K (correlatedFailoverUnitCost w δ r₂ π φ w₂ ρ S)) ↔
    S ≤ min ((p - mFloor - F / D - baseCost) / π_joint)
        ((vBar - F / (M - K) - baseCost) / π_joint)) := by
  dsimp only
  have h2KM : 0 < 2 * K - M := by linarith
  have hMK : 0 < M - K := sub_pos.mpr hKM
  have hFdiv : 0 < F / (M - K) := div_pos hF hMK
  refine ⟨h2KM, ?_⟩
  rw [le_min_iff, le_div_iff₀ hjoint, le_div_iff₀ hjoint]
  unfold correlatedFailoverUnitCost mixedEquilibriumProfit
  constructor
  · rintro ⟨h1, _, h2⟩
    constructor
    · have hdiv : mFloor + F / D ≤
          p - (w + δ + r₂ + π * (φ + w₂) + correlatedJointOutageProb π ρ * S) := by
        have hmul : (mFloor + F / D) * D ≤
            (p - (w + δ + r₂ + π * (φ + w₂) + correlatedJointOutageProb π ρ * S)) * D := by
          have hexp : (mFloor + F / D) * D = mFloor * D + F := by field_simp [hD.ne']
          linarith
        exact le_of_mul_le_mul_right hmul hD
      linarith
    · have hdiv : F / (M - K) ≤
          vBar - (w + δ + r₂ + π * (φ + w₂) + correlatedJointOutageProb π ρ * S) :=
        (div_le_iff₀ hMK).mpr h2
      linarith
  · rintro ⟨h1, h2⟩
    have hle2 : F / (M - K) ≤
        vBar - (w + δ + r₂ + π * (φ + w₂) + correlatedJointOutageProb π ρ * S) := by linarith
    refine ⟨?_, by linarith, (div_le_iff₀ hMK).mp hle2⟩
    have hle1 : mFloor + F / D ≤
        p - (w + δ + r₂ + π * (φ + w₂) + correlatedJointOutageProb π ρ * S) := by linarith
    have hmul : (mFloor + F / D) * D ≤
        (p - (w + δ + r₂ + π * (φ + w₂) + correlatedJointOutageProb π ρ * S)) * D :=
      mul_le_mul_of_nonneg_right hle1 hD.le
    have hexp : (mFloor + F / D) * D = mFloor * D + F := by field_simp [hD.ne']
    linarith

/-- **Theorem 5.5 (Impossibility of Substituting Fallback Capacity for Correlation Control):**
Even when fallback capacity covers 100% of contracted demand (`0 < D ≤ K_fb`, eliminating
supplier hold-up `bottleneckShare = 0`), exceeding the intermediate-regime competitive
correlation solvency bound (`ρ > ρ_solv`) strictly violates Pillar 4 and global viability. -/
theorem diversification_cannot_substitute_decorrelation (cfg : UnifiedBrokerageConfig)
    (hD : 0 < cfg.D) (hfull : cfg.D ≤ cfg.K_fb) (hF : 0 < cfg.F)
    (hlow : cfg.M / 2 < cfg.K) (hKM : cfg.K < cfg.M)
    (hπ0 : 0 < cfg.mh.π_L) (hπ1 : cfg.mh.π_L < 1) (hS : 0 < cfg.S)
    (hcorr_high :
      (cfg.vBar - cfg.F / (cfg.M - cfg.K) - effectivePrimaryTransfer cfg -
        cfg.δBar - cfg.r₂ - cfg.mh.π_L * (cfg.φ + cfg.w₂) - cfg.mh.π_L ^ 2 * cfg.S) /
        (cfg.mh.π_L * (1 - cfg.mh.π_L) * cfg.S) < cfg.ρ) :
    bottleneckShare cfg.D cfg.K_fb = 0 ∧
      ¬ Pillar4CompetitiveSolvent cfg ∧
      ¬ IsGloballyViableBrokerage cfg := by
  have hzero := (full_diversification_insulates_retail_spread cfg.p cfg.S cfg.mh.c₀ cfg.c_fb
    cfg.D cfg.K_fb cfg.β hD hfull).1
  have hnot4 : ¬ Pillar4CompetitiveSolvent cfg := by
    intro h4
    unfold Pillar4CompetitiveSolvent systemCorrelatedUnitCost at h4
    have hle := (competitive_correlation_solvency_threshold_iff cfg.vBar cfg.M cfg.K cfg.F
      (effectivePrimaryTransfer cfg) cfg.δBar cfg.r₂ cfg.mh.π_L cfg.φ cfg.w₂ cfg.ρ cfg.S
      hlow hKM hF hπ0 hπ1 hS).2.mp ⟨h4.2.2.1, h4.2.2.2⟩
    linarith
  exact ⟨hzero, hnot4, fun hglob => hnot4 hglob.2.2.2⟩

/-- **Theorem 5.6 (Dual Impossibility: Zero Correlation Without Fallback Fails Hold-Up):**
Even under completely independent supplier infrastructure (`ρ = 0`), insufficient fallback
capacity (`safeMarginHoldUpShare < bottleneckShare`) strictly violates bargained hold-up
viability and destroys global brokerage viability. -/
theorem decorrelation_cannot_substitute_diversification (cfg : UnifiedBrokerageConfig)
    (hD : 0 < cfg.D) (hβ : 0 < cfg.β) (hcfb : cfg.c_fb < cfg.p + cfg.S)
    (hρ0 : cfg.ρ = 0)
    (hholdup_high :
      safeMarginHoldUpShare cfg.p cfg.S cfg.mh.c₀ cfg.c_fb cfg.F cfg.D cfg.mFloor cfg.β <
        bottleneckShare cfg.D cfg.K_fb) :
    correlatedJointOutageProb cfg.mh.π_L cfg.ρ = cfg.mh.π_L ^ 2 ∧
      ¬ Pillar3HoldUpViable cfg ∧
      ¬ IsGloballyViableBrokerage cfg := by
  have hindep : correlatedJointOutageProb cfg.mh.π_L cfg.ρ = cfg.mh.π_L ^ 2 := by
    rw [hρ0]
    unfold correlatedJointOutageProb
    ring
  have hnot3 : ¬ Pillar3HoldUpViable cfg := by
    intro h3
    unfold Pillar3HoldUpViable at h3
    have hle := (margin_floor_safe_concentration_iff cfg.p cfg.S cfg.mh.c₀ cfg.c_fb cfg.F
      cfg.D cfg.mFloor cfg.β (bottleneckShare cfg.D cfg.K_fb) hD hβ hcfb).mp h3
    linarith
  exact ⟨hindep, hnot3, fun hglob => hnot3 hglob.2.2.1⟩

/-- Baseline rational moral-hazard environment for constructive sharpness witnesses. -/
noncomputable def witnessMoralHazardEnv : MoralHazardEnv where
  c₀ := 2
  c_e := 1 / 2
  π_L := 1 / 10
  π_H := 3 / 10
  q_d := 3 / 4
  α_fp := 1 / 4

/-- Knife-edge rational configuration sitting on all four viability boundaries simultaneously. -/
noncomputable def witnessKnifeEdgeConfig : UnifiedBrokerageConfig where
  D := 10
  p := 44 / 5
  mFloor := 1
  F := 10
  S := 10
  mh := witnessMoralHazardEnv
  w_offer := 7
  τ_offer := 5
  δBar := 1 / 2
  r₂ := 1 / 4
  φ := 1 / 2
  w₂ := 3
  ρ := 1 / 9
  K_fb := 45 / 8
  c_fb := 6
  β := 1 / 2
  vBar := 44 / 5
  M := 20
  K := 15

/-- Strict interior globally viable brokerage witness with positive correlation `ρ = 1/9`
and strictly positive slack on every constraint (Pillar 1, IC, clawback non-negativity,
limited-liability payment floor, Pillar 3, and Pillar 4). -/
noncomputable def witnessInteriorViableConfig : UnifiedBrokerageConfig :=
  { witnessKnifeEdgeConfig with
    p := 10
    w_offer := 81 / 10
    τ_offer := 6
    ρ := 1 / 9
    K_fb := 10
    vBar := 10 }

/-- **Theorem 5.7 (Constructive Rational Witness — Strict Interior Globally Viable Brokerage):**
Exhibits an explicit rational brokerage configuration with positive correlation (`ρ = 1/9`)
satisfying all four viability pillars simultaneously with strictly positive slack on every
individual constraint (margin floor, IC, clawback positivity, LL payment floor, hold-up
margin floor, and intermediate-regime competitive solvency). -/
theorem tight_witness_globally_viable_brokerage :
    let cfg := witnessInteriorViableConfig
    IsGloballyViableBrokerage cfg ∧
      cfg.mFloor * cfg.D < (cfg.p - systemCorrelatedUnitCost cfg) * cfg.D - cfg.F ∧
      icClawbackThreshold cfg.mh < cfg.τ_offer ∧
      0 < cfg.τ_offer ∧
      cfg.mh.c₀ < cfg.w_offer - cfg.τ_offer ∧
      cfg.mFloor * cfg.D <
        (cfg.p - bargainedWholesalePrice cfg.p cfg.S cfg.mh.c₀ cfg.c_fb cfg.β
          (bottleneckShare cfg.D cfg.K_fb)) * cfg.D - cfg.F ∧
      cfg.F <
        mixedEquilibriumProfit cfg.vBar cfg.M cfg.K (systemCorrelatedUnitCost cfg) := by
  dsimp only
  unfold IsGloballyViableBrokerage Pillar1DynamicMarginViable Pillar2MoralHazardViable
    Pillar3HoldUpViable Pillar4CompetitiveSolvent
    IsMoralHazardIC IsLimitedLiability supplierExpectedUtility icClawbackThreshold
    systemCorrelatedUnitCost correlatedFailoverUnitCost correlatedJointOutageProb
    effectivePrimaryTransfer breachSignalProb bargainedWholesalePrice bottleneckShare
    mixedEquilibriumProfit witnessInteriorViableConfig witnessKnifeEdgeConfig
    witnessMoralHazardEnv
  norm_num

/-- **Theorem 5.8 (Single-Pillar Non-Redundancy Witness 1 — Shock Margin-Floor Failure Alone):**
Exhibits an explicit rational configuration where moral-hazard IC/LL, hold-up bargaining
resistance, and competitive equilibrium solvency all hold, yet worst-case wholesale price
shock breaches the dynamic margin floor (`¬ Pillar1DynamicMarginViable`). -/
theorem tight_witness_pillar1_failure_independence :
    let cfg : UnifiedBrokerageConfig :=
      { witnessKnifeEdgeConfig with δBar := 1, K_fb := 10, vBar := 10 }
    ¬ Pillar1DynamicMarginViable cfg ∧
      Pillar2MoralHazardViable cfg ∧
      Pillar3HoldUpViable cfg ∧
      Pillar4CompetitiveSolvent cfg := by
  dsimp only
  unfold Pillar1DynamicMarginViable Pillar2MoralHazardViable
    Pillar3HoldUpViable Pillar4CompetitiveSolvent
    IsMoralHazardIC IsLimitedLiability supplierExpectedUtility
    systemCorrelatedUnitCost correlatedFailoverUnitCost correlatedJointOutageProb
    effectivePrimaryTransfer breachSignalProb bargainedWholesalePrice bottleneckShare
    mixedEquilibriumProfit witnessKnifeEdgeConfig witnessMoralHazardEnv
  norm_num

/-- **Theorem 5.9 (Single-Pillar Non-Redundancy Witness 2 — Moral-Hazard IC Failure Alone):**
Exhibits an explicit rational configuration where dynamic margin floor, limited liability
(`c₀ < w_offer - τ_offer`), hold-up resistance, and competitive solvency all hold, yet
insufficient SLA clawback fails supplier moral-hazard incentive compatibility alone
(`¬ IsMoralHazardIC` and hence `¬ Pillar2MoralHazardViable`). -/
theorem tight_witness_pillar2_failure_independence :
    let cfg : UnifiedBrokerageConfig :=
      { witnessKnifeEdgeConfig with
        p := 10, vBar := 10, ρ := 0, K_fb := 10, w_offer := 13 / 2, τ_offer := 4 }
    Pillar1DynamicMarginViable cfg ∧
      ¬ Pillar2MoralHazardViable cfg ∧
      IsLimitedLiability cfg.mh.c₀ cfg.w_offer cfg.τ_offer ∧
      ¬ IsMoralHazardIC cfg.mh cfg.w_offer cfg.τ_offer ∧
      Pillar3HoldUpViable cfg ∧
      Pillar4CompetitiveSolvent cfg := by
  dsimp only
  unfold Pillar1DynamicMarginViable Pillar2MoralHazardViable
    Pillar3HoldUpViable Pillar4CompetitiveSolvent
    IsMoralHazardIC IsLimitedLiability supplierExpectedUtility
    systemCorrelatedUnitCost correlatedFailoverUnitCost correlatedJointOutageProb
    effectivePrimaryTransfer breachSignalProb bargainedWholesalePrice bottleneckShare
    mixedEquilibriumProfit witnessKnifeEdgeConfig witnessMoralHazardEnv
  norm_num

/-- **Theorem 5.10 (Single-Pillar Non-Redundancy Witness 3 — Bottleneck Hold-Up Failure Alone):**
Exhibits an explicit rational configuration with zero correlation (`ρ = 0`), satisfied
moral-hazard IC/LL, and satisfied shock margin floor and competitive solvency, yet zero
fallback capacity (`K_fb = 0`) enables the bottleneck supplier to extract more than 100%
of the retail price (`¬ Pillar3HoldUpViable`). -/
theorem tight_witness_pillar3_failure_independence :
    let cfg : UnifiedBrokerageConfig :=
      { witnessKnifeEdgeConfig with p := 9, vBar := 10, ρ := 0, K_fb := 0 }
    Pillar1DynamicMarginViable cfg ∧
      Pillar2MoralHazardViable cfg ∧
      ¬ Pillar3HoldUpViable cfg ∧
      Pillar4CompetitiveSolvent cfg ∧
      cfg.p < bargainedWholesalePrice cfg.p cfg.S cfg.mh.c₀ cfg.c_fb cfg.β
        (bottleneckShare cfg.D cfg.K_fb) := by
  dsimp only
  unfold Pillar1DynamicMarginViable Pillar2MoralHazardViable
    Pillar3HoldUpViable Pillar4CompetitiveSolvent
    IsMoralHazardIC IsLimitedLiability supplierExpectedUtility
    systemCorrelatedUnitCost correlatedFailoverUnitCost correlatedJointOutageProb
    effectivePrimaryTransfer breachSignalProb bargainedWholesalePrice bottleneckShare
    mixedEquilibriumProfit witnessKnifeEdgeConfig witnessMoralHazardEnv
  norm_num

/-- **Theorem 5.11 (Single-Pillar Non-Redundancy Witness 4 — Correlated Insolvency Alone):**
Exhibits an explicit rational configuration with 100% fallback diversification (`K_fb = D`),
satisfied moral-hazard IC/LL, and satisfied contracted margin floor, yet common-mode full
supplier correlation (`ρ = 1`) induces competitive Bertrand-Edgeworth insolvency
(`¬ Pillar4CompetitiveSolvent`). -/
theorem tight_witness_pillar4_failure_independence :
    let cfg : UnifiedBrokerageConfig :=
      { witnessKnifeEdgeConfig with p := 10, vBar := 9, ρ := 1, K_fb := 10 }
    Pillar1DynamicMarginViable cfg ∧
      Pillar2MoralHazardViable cfg ∧
      Pillar3HoldUpViable cfg ∧
      ¬ Pillar4CompetitiveSolvent cfg := by
  dsimp only
  unfold Pillar1DynamicMarginViable Pillar2MoralHazardViable
    Pillar3HoldUpViable Pillar4CompetitiveSolvent
    IsMoralHazardIC IsLimitedLiability supplierExpectedUtility
    systemCorrelatedUnitCost correlatedFailoverUnitCost correlatedJointOutageProb
    effectivePrimaryTransfer breachSignalProb bargainedWholesalePrice bottleneckShare
    mixedEquilibriumProfit witnessKnifeEdgeConfig witnessMoralHazardEnv
  norm_num

/-- **Theorem 5.12 (Exact Simultaneous Four-Pillar Knife-Edge Frontier Witness):**
Proves algebraic tightness of the Master Viability Theorem: `witnessKnifeEdgeConfig` is
globally viable while attaining exact binding equality simultaneously across all four
viability pillars (dynamic margin floor, IC + LL bounds, hold-up margin floor, and
intermediate-regime competitive equilibrium solvency). -/
theorem knife_edge_four_pillar_frontier_witness :
    let cfg := witnessKnifeEdgeConfig
    IsGloballyViableBrokerage cfg ∧
      (cfg.p - systemCorrelatedUnitCost cfg) * cfg.D - cfg.F = cfg.mFloor * cfg.D ∧
      cfg.τ_offer = icClawbackThreshold cfg.mh ∧
      cfg.w_offer - cfg.τ_offer = cfg.mh.c₀ ∧
      (cfg.p - bargainedWholesalePrice cfg.p cfg.S cfg.mh.c₀ cfg.c_fb cfg.β
        (bottleneckShare cfg.D cfg.K_fb)) * cfg.D - cfg.F = cfg.mFloor * cfg.D ∧
      mixedEquilibriumProfit cfg.vBar cfg.M cfg.K (systemCorrelatedUnitCost cfg) = cfg.F := by
  dsimp only
  unfold IsGloballyViableBrokerage Pillar1DynamicMarginViable Pillar2MoralHazardViable
    Pillar3HoldUpViable Pillar4CompetitiveSolvent
    IsMoralHazardIC IsLimitedLiability supplierExpectedUtility icClawbackThreshold
    systemCorrelatedUnitCost correlatedFailoverUnitCost correlatedJointOutageProb
    effectivePrimaryTransfer breachSignalProb bargainedWholesalePrice bottleneckShare
    mixedEquilibriumProfit witnessKnifeEdgeConfig witnessMoralHazardEnv
  norm_num

/-- Cartesian-product rational witness family parameterized by target truth profile
`(b₁, b₂, b₃, b₄) ∈ Bool⁴`, holding expected primary transfer fixed at `11/2` and
correlated system cost fixed at `67/10` inside the intermediate-capacity regime. -/
noncomputable def booleanIndependenceConfig (b₁ b₂ b₃ b₄ : Bool) : UnifiedBrokerageConfig :=
  let τ : ℝ := if b₂ then 5 else 4
  { witnessKnifeEdgeConfig with
    p := if b₁ then 10 else 8
    w_offer := 11 / 2 + 3 * τ / 10
    τ_offer := τ
    ρ := 0
    K_fb := if b₃ then 10 else 0
    vBar := 10
    K := if b₄ then 15 else 18 }

/-- **Theorem 5.13 (Complete `2^4 = 16` Boolean Independence of the Four Viability Pillars):**
Every one of the sixteen truth assignments `(b₁, b₂, b₃, b₄) ∈ Bool⁴` across Pillars 1–4
is realized by `booleanIndependenceConfig b₁ b₂ b₃ b₄` within the active intermediate-capacity
regime (`M / 2 < K < M`, `systemCorrelatedUnitCost < vBar`, and satisfied limited liability). -/
theorem complete_four_pillar_boolean_independence (b₁ b₂ b₃ b₄ : Bool) :
    let cfg := booleanIndependenceConfig b₁ b₂ b₃ b₄
    (Pillar1DynamicMarginViable cfg ↔ b₁ = true) ∧
      (Pillar2MoralHazardViable cfg ↔ b₂ = true) ∧
      (Pillar3HoldUpViable cfg ↔ b₃ = true) ∧
      (Pillar4CompetitiveSolvent cfg ↔ b₄ = true) ∧
      IsLimitedLiability cfg.mh.c₀ cfg.w_offer cfg.τ_offer ∧
      cfg.M / 2 < cfg.K ∧ cfg.K < cfg.M ∧
      systemCorrelatedUnitCost cfg < cfg.vBar := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
    (dsimp only;
     unfold booleanIndependenceConfig Pillar1DynamicMarginViable Pillar2MoralHazardViable
       Pillar3HoldUpViable Pillar4CompetitiveSolvent
       IsMoralHazardIC IsLimitedLiability supplierExpectedUtility
       systemCorrelatedUnitCost correlatedFailoverUnitCost correlatedJointOutageProb
       effectivePrimaryTransfer breachSignalProb bargainedWholesalePrice bottleneckShare
       mixedEquilibriumProfit witnessKnifeEdgeConfig witnessMoralHazardEnv;
     norm_num)

end ComputeBrokerageSla
