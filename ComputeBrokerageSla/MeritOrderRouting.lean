import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open scoped BigOperators

namespace ComputeBrokerageSla

/-!
# Multi-Supplier Merit-Order Routing and Dynamic Margin-Floor Feasibility

This module formalizes optimal workload routing by an asset-light GPU compute broker
across `n` heterogeneous external GPU suppliers parameterized by wholesale base price,
bounded wholesale price shock, capacity, outage hazard, migration overhead, and
downstream disruption exposure.
-/

/-- Specification of an external wholesale GPU supplier. -/
structure SupplierSpec where
  wholesaleBase : ℝ
  shockBound : ℝ
  capacity : ℝ
  outageProb : ℝ
  migrationCost : ℝ
  disruptionLoss : ℝ

/-- Effective unit procurement and expected outage-disruption cost under shock `δ`. -/
def effectiveUnitCost (s : SupplierSpec) (δ : ℝ) : ℝ :=
  s.wholesaleBase + δ + s.outageProb * (s.migrationCost + s.disruptionLoss)

/-- Baseline effective unit cost at zero wholesale shock. -/
def baselineUnitCost (s : SupplierSpec) : ℝ :=
  effectiveUnitCost s 0

/-- Worst-case effective unit cost at the upper wholesale shock bound. -/
def worstCaseUnitCost (s : SupplierSpec) : ℝ :=
  effectiveUnitCost s s.shockBound

/-- Capacity and demand-clearing feasibility of a multi-supplier routing vector `q`. -/
def IsFeasibleRouting {n : ℕ} (pool : Fin n → SupplierSpec) (D : ℝ) (q : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ q i ∧ q i ≤ (pool i).capacity) ∧ (∑ i, q i = D)

/-- Box-bounded wholesale shock realization `δ ∈ ∏_i [0, shockBound_i]`. -/
def IsAdmissibleShock {n : ℕ} (pool : Fin n → SupplierSpec) (δ : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ δ i ∧ δ i ≤ (pool i).shockBound

/-- Total expected routing cost under unit cost profile `c` and dispatch `q`. -/
def totalRoutingCost {n : ℕ} (c q : Fin n → ℝ) : ℝ :=
  ∑ i, c i * q i

/-- Broker realized net profit given retail SLA price `p`, demand `D`, fixed overhead `F`,
routing allocation `q`, and wholesale price shock vector `δ`. -/
def brokerNetProfit {n : ℕ} (pool : Fin n → SupplierSpec) (p D F : ℝ)
    (q δ : Fin n → ℝ) : ℝ :=
  p * D - (∑ i, effectiveUnitCost (pool i) (δ i) * q i) - F

/-- Complementary-slackness characterization of `n`-supplier merit-order dispatch
with marginal clearing shadow price `μ`. -/
def IsMeritOrderDispatch {n : ℕ} (pool : Fin n → SupplierSpec) (c : Fin n → ℝ)
    (D μ : ℝ) (q : Fin n → ℝ) : Prop :=
  IsFeasibleRouting pool D q ∧
    (∀ i, c i < μ → q i = (pool i).capacity) ∧
    (∀ i, μ < c i → q i = 0)

/-- Required retail price floor under two-tier merit-order spillover (`D ≥ K₁`). -/
noncomputable def twoTierDynamicFloor (mFloor F c₁ c₂ K₁ D : ℝ) : ℝ :=
  mFloor + (F + c₁ * K₁ + c₂ * (D - K₁)) / D

/-- **Theorem 1.1 (Aggregate Capacity Necessity):**
A demand-clearing feasible routing across `n` external suppliers exists only if
total workload demand `D` does not exceed aggregate supplier capacity. -/
theorem demand_feasibility_necessary_capacity {n : ℕ}
    (pool : Fin n → SupplierSpec) (D : ℝ) (q : Fin n → ℝ)
    (hq : IsFeasibleRouting pool D q) :
    D ≤ ∑ i, (pool i).capacity := by
  rw [← hq.2]
  exact Finset.sum_le_sum (fun i _ => (hq.1 i).2)

/-- **Theorem 1.2 (Pairwise Merit-Order Exchange Lemma):**
Reallocating `Δ ≥ 0` units of workload from higher-effective-cost supplier 2 to
lower-effective-cost supplier 1 weakly lowers routing cost, and strictly lowers
routing cost if and only if `c₁ < c₂` and `Δ > 0`. -/
theorem pairwise_merit_order_exchange (c₁ c₂ q₁ q₂ Δ : ℝ)
    (hc : c₁ ≤ c₂) (hΔ : 0 ≤ Δ) :
    c₁ * (q₁ + Δ) + c₂ * (q₂ - Δ) ≤ c₁ * q₁ + c₂ * q₂ ∧
      (c₁ * (q₁ + Δ) + c₂ * (q₂ - Δ) < c₁ * q₁ + c₂ * q₂ ↔ c₁ < c₂ ∧ 0 < Δ) := by
  have hdiff : (c₁ * q₁ + c₂ * q₂) - (c₁ * (q₁ + Δ) + c₂ * (q₂ - Δ)) = (c₂ - c₁) * Δ := by
    ring
  have hnonneg : 0 ≤ (c₂ - c₁) * Δ := mul_nonneg (sub_nonneg.mpr hc) hΔ
  refine ⟨by linarith, ?_⟩
  constructor
  · intro hlt
    have hpos : 0 < (c₂ - c₁) * Δ := by linarith
    rcases (mul_pos_iff.mp hpos) with ⟨hc', hΔ'⟩ | ⟨hc', _⟩
    · exact ⟨by linarith, hΔ'⟩
    · exfalso
      linarith
  · rintro ⟨hc', hΔ'⟩
    have hpos : 0 < (c₂ - c₁) * Δ := mul_pos (sub_pos.mpr hc') hΔ'
    linarith

/-- **Theorem 1.3 (Two-Tier Merit-Order Dispatch Global Optimality):**
When `c₁ ≤ c₂` and `0 ≤ D ≤ K₁ + K₂`, prioritizing tier 1 up to `min D K₁` and routing
residual spillover `D - min D K₁` to tier 2 is capacity-feasible and globally minimizes
total routing cost over all feasible two-supplier allocations. -/
theorem two_supplier_merit_order_optimal (c₁ c₂ K₁ K₂ D : ℝ)
    (hc : c₁ ≤ c₂) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hD0 : 0 ≤ D) (hDK : D ≤ K₁ + K₂) :
    let q₁Star := min D K₁
    let q₂Star := D - min D K₁
    (0 ≤ q₁Star ∧ q₁Star ≤ K₁) ∧
    (0 ≤ q₂Star ∧ q₂Star ≤ K₂) ∧
    q₁Star + q₂Star = D ∧
    ∀ q₁ q₂ : ℝ, q₁ ≤ K₁ → 0 ≤ q₂ → q₁ + q₂ = D →
      c₁ * q₁Star + c₂ * q₂Star ≤ c₁ * q₁ + c₂ * q₂ := by
  dsimp only
  have hq1_nonneg : 0 ≤ min D K₁ := le_min hD0 hK₁
  have hq1_le_K1 : min D K₁ ≤ K₁ := min_le_right D K₁
  have hq1_le_D : min D K₁ ≤ D := min_le_left D K₁
  have hq2_nonneg : 0 ≤ D - min D K₁ := sub_nonneg.mpr hq1_le_D
  have hq2_le_K2 : D - min D K₁ ≤ K₂ := by
    rcases le_total D K₁ with hle | hge
    · rw [min_eq_left hle]
      linarith
    · rw [min_eq_right hge]
      linarith
  refine ⟨⟨hq1_nonneg, hq1_le_K1⟩, ⟨hq2_nonneg, hq2_le_K2⟩, by ring, ?_⟩
  intro q₁ q₂ hq₁K hq₂0 hsum
  have hq1_le_star : q₁ ≤ min D K₁ := by
    apply le_min
    · linarith
    · exact hq₁K
  have hdiff : (c₁ * q₁ + c₂ * q₂) - (c₁ * min D K₁ + c₂ * (D - min D K₁)) =
      (c₂ - c₁) * (min D K₁ - q₁) := by
    have hq2_eq : q₂ = D - q₁ := by linarith
    rw [hq2_eq]
    ring
  have hprod : 0 ≤ (c₂ - c₁) * (min D K₁ - q₁) :=
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hq1_le_star)
  linarith

/-- Pointwise complementary-slackness non-negativity for LP merit-order optimality. -/
lemma merit_order_term_nonneg {n : ℕ} (pool : Fin n → SupplierSpec) (c : Fin n → ℝ)
    (D μ : ℝ) (qStar q : Fin n → ℝ)
    (hStar : IsMeritOrderDispatch pool c D μ qStar)
    (hq : IsFeasibleRouting pool D q) (i : Fin n) :
    0 ≤ (c i - μ) * (q i - qStar i) := by
  rcases lt_trichotomy (c i) μ with hlt | heq | hgt
  · have hqStar : qStar i = (pool i).capacity := hStar.2.1 i hlt
    have hle : q i - qStar i ≤ 0 := by
      rw [hqStar]
      linarith [(hq.1 i).2]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hle
  · rw [heq, sub_self, zero_mul]
  · have hqStar : qStar i = 0 := hStar.2.2 i hgt
    have hge : 0 ≤ q i - qStar i := by
      rw [hqStar]
      linarith [(hq.1 i).1]
    exact mul_nonneg (by linarith) hge

/-- **Theorem 1.4 (`N`-Supplier Merit-Order LP Dual Shadow-Price Optimality):**
Any dispatch `qStar` satisfying complementary slackness around a marginal shadow price `μ`
globally minimizes total routing cost across all feasible `n`-supplier allocations. -/
theorem merit_order_lp_duality_optimality {n : ℕ}
    (pool : Fin n → SupplierSpec) (c : Fin n → ℝ) (D μ : ℝ)
    (qStar q : Fin n → ℝ)
    (hStar : IsMeritOrderDispatch pool c D μ qStar)
    (hq : IsFeasibleRouting pool D q) :
    totalRoutingCost c qStar ≤ totalRoutingCost c q := by
  unfold totalRoutingCost
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, (c i - μ) * (q i - qStar i) :=
    Finset.sum_nonneg (fun i _ => merit_order_term_nonneg pool c D μ qStar q hStar hq i)
  have hsum_eq :
      (∑ i : Fin n, (c i - μ) * (q i - qStar i)) =
        (∑ i : Fin n, c i * q i) - (∑ i : Fin n, c i * qStar i) -
          μ * ((∑ i : Fin n, q i) - (∑ i : Fin n, qStar i)) := by
    have h1 : ∀ i : Fin n,
        (c i - μ) * (q i - qStar i) =
          (c i * q i - c i * qStar i) - (μ * q i - μ * qStar i) := by
      intro i; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hq.2, hStar.1.2, sub_self, mul_zero, sub_zero] at hsum_eq
  linarith

/-- **Theorem 1.5 (Off-Margin Uniqueness of Optimal Multi-Supplier Routing):**
In any cost-minimizing routing allocation, every infra-marginal supplier (`c_i < μ`) must be
saturated at full capacity and every supra-marginal supplier (`c_i > μ`) must remain idle. -/
theorem merit_order_strict_uniqueness_off_margin {n : ℕ}
    (pool : Fin n → SupplierSpec) (c : Fin n → ℝ) (D μ : ℝ)
    (qStar q : Fin n → ℝ)
    (hStar : IsMeritOrderDispatch pool c D μ qStar)
    (hq : IsFeasibleRouting pool D q)
    (hopt : totalRoutingCost c q ≤ totalRoutingCost c qStar) :
    ∀ i : Fin n, (c i < μ → q i = (pool i).capacity) ∧ (μ < c i → q i = 0) := by
  unfold totalRoutingCost at hopt
  have hsum_eq :
      (∑ i : Fin n, (c i - μ) * (q i - qStar i)) =
        (∑ i : Fin n, c i * q i) - (∑ i : Fin n, c i * qStar i) := by
    have h1 : ∀ i : Fin n,
        (c i - μ) * (q i - qStar i) =
          (c i * q i - c i * qStar i) - (μ * q i - μ * qStar i) := by
      intro i; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hq.2, hStar.1.2]
    ring
  have hsum_nonpos : (∑ i : Fin n, (c i - μ) * (q i - qStar i)) ≤ 0 := by linarith
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, (c i - μ) * (q i - qStar i) :=
    Finset.sum_nonneg (fun j _ => merit_order_term_nonneg pool c D μ qStar q hStar hq j)
  have hsum_zero : (∑ i : Fin n, (c i - μ) * (q i - qStar i)) = 0 :=
    le_antisymm hsum_nonpos hsum_nonneg
  have hall_zero : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (c j - μ) * (q j - qStar j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => merit_order_term_nonneg pool c D μ qStar q hStar hq j)).mp hsum_zero
  intro i
  have hi := hall_zero i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi with hc_eq | hq_eq
  · constructor
    · intro hlt; exfalso; linarith
    · intro hgt; exfalso; linarith
  · have hqi : q i = qStar i := sub_eq_zero.mp hq_eq
    exact ⟨fun hlt => hqi.trans (hStar.2.1 i hlt), fun hgt => hqi.trans (hStar.2.2 i hgt)⟩

/-- **Theorem 1.6 (Outage-Adjusted Merit-Order Reversal Threshold):**
When supplier 1 offers a lower nominal wholesale quote (`w₁ < w₂`) but suffers higher
outage hazard (`π₂ < π₁`), supplier 2 strictly dominates supplier 1 in effective merit order
if and only if disruption loss `L` exceeds `(w₂ - w₁) / (π₁ - π₂)`. -/
theorem merit_order_reversal_iff (w₁ w₂ π₁ π₂ L : ℝ)
    (hπ : π₂ < π₁) :
    w₂ + π₂ * L < w₁ + π₁ * L ↔ (w₂ - w₁) / (π₁ - π₂) < L := by
  have hπ_pos : 0 < π₁ - π₂ := sub_pos.mpr hπ
  rw [div_lt_iff₀ hπ_pos]
  constructor <;> intro h <;> nlinarith

/-- **Theorem 1.7 (Attainment of Worst-Case Wholesale Shock Vertex):**
For any feasible routing allocation `q`, broker net profit over the shock hyperrectangle
`∏_i [0, shockBound_i]` attains its exact global minimum at the upper vertex `δ = shockBound`. -/
theorem worst_case_shock_profit_attained {n : ℕ}
    (pool : Fin n → SupplierSpec) (p D F : ℝ) (q : Fin n → ℝ)
    (hq : IsFeasibleRouting pool D q)
    (hbound : ∀ i, 0 ≤ (pool i).shockBound) :
    IsAdmissibleShock pool (fun i => (pool i).shockBound) ∧
      ∀ δ : Fin n → ℝ, IsAdmissibleShock pool δ →
        brokerNetProfit pool p D F q (fun i => (pool i).shockBound) ≤
          brokerNetProfit pool p D F q δ := by
  refine ⟨fun i => ⟨hbound i, le_rfl⟩, ?_⟩
  intro δ hδ
  unfold brokerNetProfit
  have hcost :
      (∑ i, effectiveUnitCost (pool i) (δ i) * q i) ≤
        ∑ i, effectiveUnitCost (pool i) ((pool i).shockBound) * q i := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (hq.1 i).1
    unfold effectiveUnitCost
    linarith [(hδ i).2]
  linarith

/-- **Theorem 1.8 (Exact Dynamic Margin-Floor Feasibility Characterization):**
Given a feasible routing `q` for demand `D > 0`, the broker preserves net profit at least
`mFloor * D` across *every* admissible wholesale shock vector if and only if retail price `p`
meets the worst-case dynamic margin-floor rule. -/
theorem dynamic_margin_floor_iff {n : ℕ}
    (pool : Fin n → SupplierSpec) (p D F mFloor : ℝ) (q : Fin n → ℝ)
    (hq : IsFeasibleRouting pool D q)
    (hD : 0 < D)
    (hbound : ∀ i, 0 ≤ (pool i).shockBound) :
    (∀ δ : Fin n → ℝ, IsAdmissibleShock pool δ →
      mFloor * D ≤ brokerNetProfit pool p D F q δ) ↔
    mFloor + (F + ∑ i, worstCaseUnitCost (pool i) * q i) / D ≤ p := by
  have hworst := worst_case_shock_profit_attained pool p D F q hq hbound
  constructor
  · intro hall
    have hval := hall (fun i => (pool i).shockBound) hworst.1
    unfold brokerNetProfit at hval
    have hcost_eq :
        (∑ i, effectiveUnitCost (pool i) ((pool i).shockBound) * q i) =
          ∑ i, worstCaseUnitCost (pool i) * q i := rfl
    rw [hcost_eq] at hval
    rw [← sub_nonneg]
    have hmul : 0 ≤ (p - (mFloor + (F + ∑ i, worstCaseUnitCost (pool i) * q i) / D)) * D := by
      have hexp :
          (p - (mFloor + (F + ∑ i, worstCaseUnitCost (pool i) * q i) / D)) * D =
            p * D - (∑ i, worstCaseUnitCost (pool i) * q i) - F - mFloor * D := by
        field_simp [hD.ne']
        ring
      rw [hexp]
      linarith
    exact nonneg_of_mul_nonneg_left hmul hD
  · intro hp δ hδ
    have hmin := hworst.2 δ hδ
    have hbase : mFloor * D ≤ brokerNetProfit pool p D F q (fun i => (pool i).shockBound) := by
      unfold brokerNetProfit
      have hcost_eq :
          (∑ i, effectiveUnitCost (pool i) ((pool i).shockBound) * q i) =
            ∑ i, worstCaseUnitCost (pool i) * q i := rfl
      rw [hcost_eq]
      have hmul :
          (mFloor + (F + ∑ i, worstCaseUnitCost (pool i) * q i) / D) * D ≤ p * D :=
        mul_le_mul_of_nonneg_right hp hD.le
      have hexp :
          (mFloor + (F + ∑ i, worstCaseUnitCost (pool i) * q i) / D) * D =
            mFloor * D + F + ∑ i, worstCaseUnitCost (pool i) * q i := by
        field_simp [hD.ne']
        ring
      linarith
    exact le_trans hbase hmin

/-- **Theorem 1.9 (Rising Volume-Weighted Procurement Cost under Spillover Demand Surges):**
Under two-tier merit-order routing with `c₁ < c₂` and positive primary capacity `K₁ > 0`,
volume-weighted average procurement cost strictly increases with demand `D ≥ K₁`. -/
theorem demand_surge_average_cost_strict_mono (c₁ c₂ K₁ D₁ D₂ : ℝ)
    (hK₁ : 0 < K₁) (hc : c₁ < c₂) (hD₁ : K₁ ≤ D₁) (hD : D₁ < D₂) :
    (c₁ * K₁ + c₂ * (D₁ - K₁)) / D₁ < (c₁ * K₁ + c₂ * (D₂ - K₁)) / D₂ := by
  have hD₁_pos : 0 < D₁ := lt_of_lt_of_le hK₁ hD₁
  have hD₂_pos : 0 < D₂ := lt_trans hD₁_pos hD
  rw [div_lt_div_iff₀ hD₁_pos hD₂_pos]
  have hdiff :
      (c₁ * K₁ + c₂ * (D₂ - K₁)) * D₁ - (c₁ * K₁ + c₂ * (D₁ - K₁)) * D₂ =
        (c₂ - c₁) * K₁ * (D₂ - D₁) := by
    ring
  have hpos : 0 < (c₂ - c₁) * K₁ * (D₂ - D₁) :=
    mul_pos (mul_pos (sub_pos.mpr hc) hK₁) (sub_pos.mpr hD)
  linarith

/-- **Theorem 1.10 (Economies-of-Scale vs. Spillover-Congestion Phase Transition):**
For spillover demands `K₁ ≤ D₁ < D₂`, the dynamic margin-floor price strictly increases with
demand if and only if tier-2 spillover cost excess `(c₂ - c₁) * K₁` exceeds fixed overhead `F`. -/
theorem demand_shift_dynamic_floor_direction_iff (mFloor F c₁ c₂ K₁ D₁ D₂ : ℝ)
    (hK₁ : 0 < K₁) (hD₁ : K₁ ≤ D₁) (hD : D₁ < D₂) :
    twoTierDynamicFloor mFloor F c₁ c₂ K₁ D₁ < twoTierDynamicFloor mFloor F c₁ c₂ K₁ D₂ ↔
      F < (c₂ - c₁) * K₁ := by
  have hD₁_pos : 0 < D₁ := lt_of_lt_of_le hK₁ hD₁
  have hD₂_pos : 0 < D₂ := lt_trans hD₁_pos hD
  unfold twoTierDynamicFloor
  have hlt_iff :
      mFloor + (F + c₁ * K₁ + c₂ * (D₁ - K₁)) / D₁ <
        mFloor + (F + c₁ * K₁ + c₂ * (D₂ - K₁)) / D₂ ↔
      (F + c₁ * K₁ + c₂ * (D₁ - K₁)) * D₂ <
        (F + c₁ * K₁ + c₂ * (D₂ - K₁)) * D₁ := by
    constructor
    · intro h
      have h' : (F + c₁ * K₁ + c₂ * (D₁ - K₁)) / D₁ <
          (F + c₁ * K₁ + c₂ * (D₂ - K₁)) / D₂ := by linarith
      exact (div_lt_div_iff₀ hD₁_pos hD₂_pos).mp h'
    · intro h
      have h' : (F + c₁ * K₁ + c₂ * (D₁ - K₁)) / D₁ <
          (F + c₁ * K₁ + c₂ * (D₂ - K₁)) / D₂ := (div_lt_div_iff₀ hD₁_pos hD₂_pos).mpr h
      linarith
  rw [hlt_iff]
  have hident :
      (F + c₁ * K₁ + c₂ * (D₂ - K₁)) * D₁ - (F + c₁ * K₁ + c₂ * (D₁ - K₁)) * D₂ =
        ((c₂ - c₁) * K₁ - F) * (D₂ - D₁) := by
    ring
  have hD_diff : 0 < D₂ - D₁ := sub_pos.mpr hD
  constructor
  · intro h
    have hmul_pos : 0 < ((c₂ - c₁) * K₁ - F) * (D₂ - D₁) := by linarith
    have hsub_pos : 0 < (c₂ - c₁) * K₁ - F :=
      pos_of_mul_pos_left hmul_pos hD_diff.le
    linarith
  · intro h
    have hmul_pos : 0 < ((c₂ - c₁) * K₁ - F) * (D₂ - D₁) :=
      mul_pos (sub_pos.mpr h) hD_diff
    linarith

/-- **Theorem 1.11 (Myopic vs. Shock-Robust Routing Margin Breach):**
Suppose supplier 1 has lower baseline cost (`baselineUnitCost s₁ < baselineUnitCost s₂`)
while supplier 2 has lower worst-case shocked cost (`worstCaseUnitCost s₂ < worstCaseUnitCost s₁`).
For any retail price `p` in the robust-viable band
`[mFloor + worstCaseUnitCost s₂ + F/D, mFloor + worstCaseUnitCost s₁ + F/D)`,
routing `D > 0` to supplier 2 satisfies the worst-case margin floor whereas myopic routing
to supplier 1 strictly breaches it. -/
theorem myopic_vs_robust_routing_shortfall (s₁ s₂ : SupplierSpec)
    (p D F mFloor : ℝ)
    (hD : 0 < D)
    (hmyopic : baselineUnitCost s₁ < baselineUnitCost s₂)
    (hrobust : worstCaseUnitCost s₂ < worstCaseUnitCost s₁)
    (hp_low : mFloor + worstCaseUnitCost s₂ + F / D ≤ p)
    (hp_high : p < mFloor + worstCaseUnitCost s₁ + F / D) :
    p * D - baselineUnitCost s₂ * D - F < p * D - baselineUnitCost s₁ * D - F ∧
      mFloor * D ≤ p * D - worstCaseUnitCost s₂ * D - F ∧
      p * D - worstCaseUnitCost s₁ * D - F < mFloor * D ∧
      0 < (worstCaseUnitCost s₁ - worstCaseUnitCost s₂) * D := by
  have h0 : baselineUnitCost s₁ * D < baselineUnitCost s₂ * D :=
    mul_lt_mul_of_pos_right hmyopic hD
  have h1 : (mFloor + worstCaseUnitCost s₂ + F / D) * D ≤ p * D :=
    mul_le_mul_of_nonneg_right hp_low hD.le
  have h2 : p * D < (mFloor + worstCaseUnitCost s₁ + F / D) * D :=
    mul_lt_mul_of_pos_right hp_high hD
  have hexp₂ : (mFloor + worstCaseUnitCost s₂ + F / D) * D =
      mFloor * D + worstCaseUnitCost s₂ * D + F := by
    field_simp [hD.ne']
  have hexp₁ : (mFloor + worstCaseUnitCost s₁ + F / D) * D =
      mFloor * D + worstCaseUnitCost s₁ * D + F := by
    field_simp [hD.ne']
  have hgap : 0 < (worstCaseUnitCost s₁ - worstCaseUnitCost s₂) * D :=
    mul_pos (sub_pos.mpr hrobust) hD
  refine ⟨by linarith, by linarith, by linarith, hgap⟩

/-- **Theorem 1.12 (Diversification Concentration Cap under Idiosyncratic Price Spikes):**
Capping each supplier's allocation share at `q_i ≤ α * D` (`0 ≤ α ≤ 1`) bounds total loss from
any single-supplier price spike `δ̂ ≥ 0` to `α * δ̂ * D`, saving at least `(1 - α) * δ̂ * D`
relative to single-sourced exposure. -/
theorem diversification_cap_idiosyncratic_shock_bound {n : ℕ}
    (q δ : Fin n → ℝ) (k : Fin n) (α D δHat : ℝ)
    (hδHat : 0 ≤ δHat)
    (hcap : ∀ i, 0 ≤ q i ∧ q i ≤ α * D)
    (hspike_k : δ k = δHat)
    (hspike_other : ∀ i, i ≠ k → δ i = 0) :
    (∑ i, δ i * q i) ≤ α * δHat * D ∧
      (1 - α) * δHat * D ≤ δHat * D - ∑ i, δ i * q i := by
  have hsum_single : (∑ i, δ i * q i) = δ k * q k := by
    rw [Finset.sum_eq_single k]
    · intro i _ hik
      rw [hspike_other i hik, zero_mul]
    · intro hk
      exfalso
      exact hk (Finset.mem_univ k)
  rw [hsum_single, hspike_k]
  have hqk : δHat * q k ≤ δHat * (α * D) :=
    mul_le_mul_of_nonneg_left (hcap k).2 hδHat
  refine ⟨by linarith, by linarith⟩

/-- **Theorem 1.13 (Uniform Dynamic Margin-Floor Sufficiency Across a Demand Band):**
Because net profit slack `(p - mFloor - c₂) * D + (c₂ - c₁) * K₁ - F` is affine in `D`
across `[D_min, D_max] ⊆ [K₁, ∞)`, a single retail price `p` satisfies the dynamic margin floor
for every `D ∈ [D_min, D_max]` if and only if it satisfies the floor at the two endpoints. -/
theorem uniform_margin_floor_across_demand_band_iff
    (mFloor F c₁ c₂ K₁ D_min D_max p : ℝ)
    (hK₁ : 0 < K₁) (hmin : K₁ ≤ D_min) (hband : D_min ≤ D_max) :
    (∀ D : ℝ, D_min ≤ D ∧ D ≤ D_max →
      twoTierDynamicFloor mFloor F c₁ c₂ K₁ D ≤ p) ↔
    max (twoTierDynamicFloor mFloor F c₁ c₂ K₁ D_min)
        (twoTierDynamicFloor mFloor F c₁ c₂ K₁ D_max) ≤ p := by
  have hDmin_pos : 0 < D_min := lt_of_lt_of_le hK₁ hmin
  have hDmax_pos : 0 < D_max := lt_of_lt_of_le hDmin_pos hband
  have hpoint : ∀ D : ℝ, 0 < D →
      (twoTierDynamicFloor mFloor F c₁ c₂ K₁ D ≤ p ↔
        0 ≤ (p - mFloor - c₂) * D + (c₂ - c₁) * K₁ - F) := by
    intro D hD_pos
    unfold twoTierDynamicFloor
    constructor
    · intro h
      have hmul : (mFloor + (F + c₁ * K₁ + c₂ * (D - K₁)) / D) * D ≤ p * D :=
        mul_le_mul_of_nonneg_right h hD_pos.le
      have hexp : (mFloor + (F + c₁ * K₁ + c₂ * (D - K₁)) / D) * D =
          mFloor * D + F + c₁ * K₁ + c₂ * (D - K₁) := by
        field_simp [hD_pos.ne']
        ring
      linarith
    · intro h
      have hle : mFloor * D + F + c₁ * K₁ + c₂ * (D - K₁) ≤ p * D := by linarith
      have hexp : mFloor + (F + c₁ * K₁ + c₂ * (D - K₁)) / D =
          (mFloor * D + F + c₁ * K₁ + c₂ * (D - K₁)) / D := by
        field_simp [hD_pos.ne']
        ring
      rw [hexp, div_le_iff₀ hD_pos]
      exact hle
  rw [max_le_iff]
  constructor
  · intro hall
    exact ⟨hall D_min ⟨le_rfl, hband⟩, hall D_max ⟨hband, le_rfl⟩⟩
  · rintro ⟨h1, h2⟩ D ⟨hD1, hD2⟩
    have hD_pos : 0 < D := lt_of_lt_of_le hDmin_pos hD1
    rw [hpoint D hD_pos]
    have ha : 0 ≤ (p - mFloor - c₂) * D_min + (c₂ - c₁) * K₁ - F :=
      (hpoint D_min hDmin_pos).mp h1
    have hb : 0 ≤ (p - mFloor - c₂) * D_max + (c₂ - c₁) * K₁ - F :=
      (hpoint D_max hDmax_pos).mp h2
    rcases le_total 0 (p - mFloor - c₂) with hslope_pos | hslope_neg
    · have hmul : (p - mFloor - c₂) * D_min ≤ (p - mFloor - c₂) * D :=
        mul_le_mul_of_nonneg_left hD1 hslope_pos
      linarith
    · have hmul : (p - mFloor - c₂) * D_max ≤ (p - mFloor - c₂) * D :=
        mul_le_mul_of_nonpos_left hD2 hslope_neg
      linarith

end ComputeBrokerageSla
