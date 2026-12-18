import ComputeBrokerageSla.MeritOrderRouting
import Mathlib.Analysis.MeanInequalities

namespace ComputeBrokerageSla

/-!
# Strategic Supplier–Broker Bargaining and Hold-Up Equilibrium

This module formalizes bilateral wholesale pricing between a GPU compute broker
holding multi-supplier fallback capacity `K_fb` and a strategic low-cost upstream
GPU supplier:
1. Ex-ante expected equilibrium price in the sequential random-proposer
   take-it-or-leave-it game (with responder acceptance at indifference under
   non-negative gains from trade, including the zero-surplus singleton IR case), and
2. Global maximization of the generalized asymmetric Nash bargaining product
   under strictly positive gains from trade.

Downstream comparative-static results on `bargainedWholesalePrice` evaluate that
closed-form price schedule across `ℝ`; on the non-negative-surplus domain
`(p - c₀) * D ≥ d_brk` (for which primary cost-tier ordering `c₀ ≤ c_fb ≤ p + S_nd`
with `D > 0` and `0 ≤ K_fb` is sufficient), it gives the ex-ante expected wholesale
price under the accepted optimal offers `(w_sup, w_brk)` of
`random_proposer_spe_wholesale_price` (selecting those accepted optimal proposals at
the zero-surplus boundary, where proposers are indifferent to disagreement), and on
the positive-surplus domain `(p - c₀) * D > d_brk` it equals the deterministic
asymmetric Nash bargaining price of `nash_product_global_maximizer`.
-/

/-- Broker's disagreement (outside-option) payoff when negotiation with primary
supplier 0 breaks down: fallback capacity `min D K_fb` is deployed at cost `c_fb`,
while uncovered shortfall `D - min D K_fb` incurs SLA non-delivery penalty `S_nd`. -/
def brokerDisagreementPayoff (p S_nd c_fb D K_fb : ℝ) : ℝ :=
  p * D - c_fb * min D K_fb - (p + S_nd) * (D - min D K_fb)

/-- Pivotal bottleneck concentration share `h ∈ [0, 1]` of primary supplier 0,
measuring the fraction of contracted demand `D` uncovered by fallback capacity `K_fb`. -/
noncomputable def bottleneckShare (D K_fb : ℝ) : ℝ :=
  1 - min D K_fb / D

/-- Wholesale unit price schedule as a function of supplier bargaining weight `β`
and pivotal bottleneck concentration share `h`. Gives the ex-ante expected wholesale
price under the accepted optimal offers `(w_sup, w_brk)` whenever joint gains from
trade `(p - c₀) * D - d_brk` are non-negative, and equals the deterministic asymmetric
Nash bargaining price whenever joint gains from trade are strictly positive. -/
def bargainedWholesalePrice (p S_nd c₀ c_fb β h : ℝ) : ℝ :=
  c₀ + β * (c_fb - c₀) + β * (p + S_nd - c_fb) * h

/-- Generalized asymmetric Nash bargaining product over wholesale unit price `w`. -/
noncomputable def nashProduct (c₀ p D d_brk β w : ℝ) : ℝ :=
  ((w - c₀) * D) ^ β * (p * D - w * D - d_brk) ^ (1 - β)

/-- Critical bottleneck concentration threshold at which the upstream supplier
extracts 100% of the broker's gross retail SLA price (`w^* ≥ p`). -/
noncomputable def criticalHoldUpShare (p S_nd c₀ c_fb β : ℝ) : ℝ :=
  (p - c₀ - β * (c_fb - c₀)) / (β * (p + S_nd - c_fb))

/-- Raw algebraic bottleneck concentration cutoff preserving broker dynamic margin floor
`mFloor` after fixed overhead `F`. Because physical shares lie in `[0, 1]`, when this raw
cutoff is non-negative the largest physically feasible share is `min 1 safeMarginHoldUpShare`. -/
noncomputable def safeMarginHoldUpShare (p S_nd c₀ c_fb F D mFloor β : ℝ) : ℝ :=
  (p - mFloor - F / D - c₀ - β * (c_fb - c₀)) / (β * (p + S_nd - c_fb))

/-- Realized supplier payoff when proposing take-it-or-leave-it wholesale price `w`,
given responder (broker) acceptance at indifference `(p - w) * D ≥ d_brk`. -/
noncomputable def supplierProposalPayoff (c₀ p D d_brk w : ℝ) : ℝ :=
  if d_brk ≤ (p - w) * D then (w - c₀) * D else 0

/-- Realized broker payoff when proposing take-it-or-leave-it wholesale price `w`,
given responder (supplier) acceptance at indifference `w ≥ c₀`. -/
noncomputable def brokerProposalPayoff (c₀ p D d_brk w : ℝ) : ℝ :=
  if c₀ ≤ w then (p - w) * D else d_brk

/-- **Theorem 3.1 (Piecewise Structure and Monotonicity of Broker Outside Option):**
Characterizes the broker's disagreement payoff under full fallback coverage (`D ≤ K_fb`)
versus incomplete bottleneck coverage (`K_fb ≤ D`), and proves strict monotonicity in `K_fb`
on `[0, D]` whenever fallback execution beats SLA default (`c_fb < p + S_nd`). -/
theorem broker_disagreement_payoff_regimes_and_monotonicity
    (p S_nd c_fb D : ℝ) :
    (∀ K_fb : ℝ, D ≤ K_fb →
      brokerDisagreementPayoff p S_nd c_fb D K_fb = (p - c_fb) * D) ∧
    (∀ K_fb : ℝ, K_fb ≤ D →
      brokerDisagreementPayoff p S_nd c_fb D K_fb =
        (p - c_fb) * K_fb - S_nd * (D - K_fb)) ∧
    (∀ K₁ K₂ : ℝ, c_fb < p + S_nd → K₁ < K₂ → K₂ ≤ D →
      brokerDisagreementPayoff p S_nd c_fb D K₁ <
        brokerDisagreementPayoff p S_nd c_fb D K₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K_fb hge
    unfold brokerDisagreementPayoff
    rw [min_eq_left hge]
    ring
  · intro K_fb hle
    unfold brokerDisagreementPayoff
    rw [min_eq_right hle]
    ring
  · intro K₁ K₂ hcfb hlt hle₂
    unfold brokerDisagreementPayoff
    rw [min_eq_right (le_trans hlt.le hle₂), min_eq_right hle₂]
    have hpos : 0 < (p + S_nd - c_fb) * (K₂ - K₁) :=
      mul_pos (sub_pos.mpr hcfb) (sub_pos.mpr hlt)
    nlinarith

/-- **Theorem 3.2 (Sequential Best-Response Offers and Ex-Ante Expected Price in Random-Proposer Bargaining):**
Under `0 < D`, responder acceptance at indifference, and non-negative joint gains from trade
`0 ≤ (p - c₀) * D - d_brk` (including the zero-surplus singleton IR boundary where `w_sup = c₀ = w_brk`
is the unique mutually acceptable price, though proposers are also indifferent to rejected offers),
supplier take-it-or-leave-it offer `w_sup = p - d_brk / D` is accepted
and globally maximizes `supplierProposalPayoff` over `ℝ`, broker offer `w_brk = c₀` is accepted
and globally maximizes `brokerProposalPayoff` over `ℝ`, and under these accepted optimal proposals
the ex-ante expected wholesale price `β * w_sup + (1 - β) * w_brk` equals
`bargainedWholesalePrice p S_nd c₀ c_fb β (bottleneckShare D K_fb)`. -/
theorem random_proposer_spe_wholesale_price
    (p S_nd c₀ c_fb D K_fb β : ℝ)
    (hD : 0 < D)
    (hsurplus : 0 ≤ (p - c₀) * D - brokerDisagreementPayoff p S_nd c_fb D K_fb) :
    let d_brk := brokerDisagreementPayoff p S_nd c_fb D K_fb
    let w_sup := p - d_brk / D
    let w_brk := c₀
    d_brk ≤ (p - w_sup) * D ∧
    0 ≤ supplierProposalPayoff c₀ p D d_brk w_sup ∧
    (∀ w : ℝ, supplierProposalPayoff c₀ p D d_brk w ≤
      supplierProposalPayoff c₀ p D d_brk w_sup) ∧
    c₀ ≤ w_brk ∧
    d_brk ≤ brokerProposalPayoff c₀ p D d_brk w_brk ∧
    (∀ w : ℝ, brokerProposalPayoff c₀ p D d_brk w ≤
      brokerProposalPayoff c₀ p D d_brk w_brk) ∧
    β * w_sup + (1 - β) * w_brk =
      bargainedWholesalePrice p S_nd c₀ c_fb β (bottleneckShare D K_fb) := by
  dsimp only
  set d_brk := brokerDisagreementPayoff p S_nd c_fb D K_fb
  let w_sup := p - d_brk / D
  have hacc_sup : d_brk ≤ (p - w_sup) * D := by
    dsimp only [w_sup]
    have hexp : (p - (p - d_brk / D)) * D = d_brk := by
      field_simp [hD.ne']
      ring
    linarith
  have hpay_sup : supplierProposalPayoff c₀ p D d_brk w_sup = (p - c₀) * D - d_brk := by
    unfold supplierProposalPayoff
    rw [if_pos hacc_sup]
    dsimp only [w_sup]
    field_simp [hD.ne']
    ring
  have hopt_sup : ∀ w : ℝ,
      supplierProposalPayoff c₀ p D d_brk w ≤ supplierProposalPayoff c₀ p D d_brk w_sup := by
    intro w
    rw [hpay_sup]
    unfold supplierProposalPayoff
    split_ifs with hacc
    · linarith
    · exact hsurplus
  have hpay_brk : brokerProposalPayoff c₀ p D d_brk c₀ = (p - c₀) * D := by
    unfold brokerProposalPayoff
    rw [if_pos le_rfl]
  have hopt_brk : ∀ w : ℝ,
      brokerProposalPayoff c₀ p D d_brk w ≤ brokerProposalPayoff c₀ p D d_brk c₀ := by
    intro w
    rw [hpay_brk]
    unfold brokerProposalPayoff
    split_ifs with hacc
    · exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    · linarith
  have hexp_price :
      β * w_sup + (1 - β) * c₀ =
        bargainedWholesalePrice p S_nd c₀ c_fb β (bottleneckShare D K_fb) := by
    apply mul_right_cancel₀ hD.ne'
    have hwsupD : w_sup * D = c_fb * min D K_fb + (p + S_nd) * (D - min D K_fb) := by
      dsimp only [w_sup, d_brk]
      unfold brokerDisagreementPayoff
      field_simp [hD.ne']
      ring
    unfold bargainedWholesalePrice bottleneckShare
    have hrhs :
        (c₀ + β * (c_fb - c₀) + β * (p + S_nd - c_fb) * (1 - min D K_fb / D)) * D =
          (1 - β) * c₀ * D + β * (c_fb * min D K_fb + (p + S_nd) * (D - min D K_fb)) := by
      field_simp [hD.ne']
      ring
    rw [hrhs]
    calc
      (β * w_sup + (1 - β) * c₀) * D = β * (w_sup * D) + (1 - β) * c₀ * D := by ring
      _ = (1 - β) * c₀ * D + β * (c_fb * min D K_fb + (p + S_nd) * (D - min D K_fb)) := by
        rw [hwsupD]; ring
  refine ⟨hacc_sup, ?_, hopt_sup, le_rfl, ?_, hopt_brk, hexp_price⟩
  · rw [hpay_sup]; exact hsurplus
  · rw [hpay_brk]; linarith

/-- **Theorem 3.3 (Global Maximization of the Asymmetric Nash Bargaining Product):**
For any real bargaining weight `β ∈ (0, 1)` and strictly positive gains from trade
`0 < (p - c₀) * D - d_brk` (so the individually rational price interval has non-empty
interior, as opposed to the zero-surplus singleton `{c₀}`),
`wStar = bargainedWholesalePrice p S_nd c₀ c_fb β (bottleneckShare D K_fb)` is individually
rational for both parties and globally maximizes the asymmetric Nash product over all
individually rational wholesale prices `w`. -/
theorem nash_product_global_maximizer
    (p S_nd c₀ c_fb D K_fb β : ℝ)
    (hD : 0 < D) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hsurplus : 0 < (p - c₀) * D - brokerDisagreementPayoff p S_nd c_fb D K_fb) :
    let d_brk := brokerDisagreementPayoff p S_nd c_fb D K_fb
    let wStar := bargainedWholesalePrice p S_nd c₀ c_fb β (bottleneckShare D K_fb)
    c₀ ≤ wStar ∧
    wStar * D ≤ p * D - d_brk ∧
    ∀ w : ℝ, c₀ ≤ w → w * D ≤ p * D - d_brk →
      nashProduct c₀ p D d_brk β w ≤ nashProduct c₀ p D d_brk β wStar := by
  dsimp only
  set d_brk := brokerDisagreementPayoff p S_nd c_fb D K_fb
  set wStar := bargainedWholesalePrice p S_nd c₀ c_fb β (bottleneckShare D K_fb)
  set surplus := (p - c₀) * D - d_brk
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hwStar_surplus : (wStar - c₀) * D = β * surplus := by
    change (bargainedWholesalePrice p S_nd c₀ c_fb β (bottleneckShare D K_fb) - c₀) * D =
      β * ((p - c₀) * D - brokerDisagreementPayoff p S_nd c_fb D K_fb)
    unfold bargainedWholesalePrice bottleneckShare brokerDisagreementPayoff
    field_simp [hD.ne']
    ring
  have hbrk_surplus : p * D - wStar * D - d_brk = (1 - β) * surplus := by
    have hsum : (wStar - c₀) * D + (p * D - wStar * D - d_brk) = surplus := by
      change (wStar - c₀) * D + (p * D - wStar * D - d_brk) = (p - c₀) * D - d_brk
      ring
    linarith
  have hc₀_le : c₀ ≤ wStar := by
    have hpos : 0 ≤ (wStar - c₀) * D := by
      rw [hwStar_surplus]
      exact mul_nonneg hβ0.le hsurplus.le
    have hsub : 0 ≤ wStar - c₀ := nonneg_of_mul_nonneg_left hpos hD
    linarith
  have hwStar_ub : wStar * D ≤ p * D - d_brk := by
    have hpos : 0 ≤ p * D - wStar * D - d_brk := by
      rw [hbrk_surplus]
      exact mul_nonneg h1mβ.le hsurplus.le
    linarith
  refine ⟨hc₀_le, hwStar_ub, ?_⟩
  intro w hwc₀ hwub
  unfold nashProduct
  set x := (w - c₀) * D
  set y := p * D - w * D - d_brk
  have hx : 0 ≤ x := mul_nonneg (sub_nonneg.mpr hwc₀) hD.le
  have hy : 0 ≤ y := by linarith
  have hxy : x + y = surplus := by
    change (w - c₀) * D + (p * D - w * D - d_brk) = (p - c₀) * D - d_brk
    ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    hβ0.le h1mβ.le (div_nonneg hx hβ0.le) (div_nonneg hy h1mβ.le) (by ring)
  have hrhs : β * (x / β) + (1 - β) * (y / (1 - β)) = surplus := by
    rw [mul_div_cancel₀ x hβ0.ne', mul_div_cancel₀ y h1mβ.ne', hxy]
  rw [hrhs, Real.div_rpow hx hβ0.le β, Real.div_rpow hy h1mβ.le (1 - β)] at hamgm
  have hdenom_pos : 0 < β ^ β * (1 - β) ^ (1 - β) :=
    mul_pos (Real.rpow_pos_of_pos hβ0 β) (Real.rpow_pos_of_pos h1mβ (1 - β))
  have hlhs_div :
      x ^ β / β ^ β * (y ^ (1 - β) / (1 - β) ^ (1 - β)) =
        (x ^ β * y ^ (1 - β)) / (β ^ β * (1 - β) ^ (1 - β)) :=
    div_mul_div_comm (x ^ β) (β ^ β) (y ^ (1 - β)) ((1 - β) ^ (1 - β))
  rw [hlhs_div, div_le_iff₀ hdenom_pos] at hamgm
  have hstar_val :
      (β * surplus) ^ β * ((1 - β) * surplus) ^ (1 - β) =
        surplus * (β ^ β * (1 - β) ^ (1 - β)) := by
    rw [Real.mul_rpow hβ0.le hsurplus.le, Real.mul_rpow h1mβ.le hsurplus.le]
    have hsurplus_pow : surplus ^ β * surplus ^ (1 - β) = surplus := by
      rw [← Real.rpow_add hsurplus β (1 - β)]
      have h1 : β + (1 - β) = 1 := by ring
      rw [h1, Real.rpow_one]
    calc
      (β ^ β * surplus ^ β) * ((1 - β) ^ (1 - β) * surplus ^ (1 - β)) =
          (surplus ^ β * surplus ^ (1 - β)) * (β ^ β * (1 - β) ^ (1 - β)) := by ring
      _ = surplus * (β ^ β * (1 - β) ^ (1 - β)) := by rw [hsurplus_pow]
  rw [hwStar_surplus, hbrk_surplus, hstar_val]
  exact hamgm

/-- **Theorem 3.4 (Full-Diversification Insulation from Retail Spread and SLA Hold-Up):**
Whenever fallback capacity covers total demand (`0 < D ≤ K_fb`), pivotal share `h = 0` and
the bargained wholesale price reduces to `(1 - β) * c₀ + β * c_fb`, completely insulating
wholesale procurement from retail price `p` and downstream SLA penalty `S_nd`. -/
theorem full_diversification_insulates_retail_spread
    (p S_nd c₀ c_fb D K_fb β : ℝ)
    (hD : 0 < D) (hcov : D ≤ K_fb) :
    bottleneckShare D K_fb = 0 ∧
      bargainedWholesalePrice p S_nd c₀ c_fb β (bottleneckShare D K_fb) =
        (1 - β) * c₀ + β * c_fb := by
  have hzero : bottleneckShare D K_fb = 0 := by
    unfold bottleneckShare
    rw [min_eq_left hcov, div_self hD.ne', sub_self]
  refine ⟨hzero, ?_⟩
  rw [hzero]
  unfold bargainedWholesalePrice
  ring

/-- **Theorem 3.5 (Hold-Up Rent Monotonicity in Bottleneck Concentration):**
Whenever `0 < β` and fallback execution is cheaper than SLA default (`c_fb < p + S_nd`),
the bargained wholesale price strictly increases with pivotal bottleneck share `h`. -/
theorem holdup_rent_monotone_in_bottleneck_share
    (p S_nd c₀ c_fb β h₁ h₂ : ℝ)
    (hβ : 0 < β) (hcfb : c_fb < p + S_nd) (hh : h₁ < h₂) :
    bargainedWholesalePrice p S_nd c₀ c_fb β h₁ <
      bargainedWholesalePrice p S_nd c₀ c_fb β h₂ := by
  unfold bargainedWholesalePrice
  have hpos : 0 < β * (p + S_nd - c_fb) * (h₂ - h₁) :=
    mul_pos (mul_pos hβ (sub_pos.mpr hcfb)) (sub_pos.mpr hh)
  linarith

/-- **Theorem 3.6 (Multi-Supplier Fallback Pool Hold-Up Compression Rate):**
With `m` symmetric fallback suppliers each supplying effective post-shock capacity `k_eff > 0`,
adding an `(m + 1)`-th fallback supplier while `(m + 1) * k_eff ≤ D` strictly compresses
the bargained wholesale price by exact decrement `β * (p + S_nd - c_fb) * (k_eff / D) > 0`. -/
theorem multi_supplier_pool_holdup_compression
    (p S_nd c₀ c_fb D k_eff β : ℝ) (m : ℕ)
    (hD : 0 < D) (hk : 0 < k_eff) (hβ : 0 < β) (hcfb : c_fb < p + S_nd)
    (hsub : ((m + 1 : ℕ) : ℝ) * k_eff ≤ D) :
    bargainedWholesalePrice p S_nd c₀ c_fb β (bottleneckShare D (((m : ℝ) * k_eff))) -
      bargainedWholesalePrice p S_nd c₀ c_fb β (bottleneckShare D ((((m + 1 : ℕ) : ℝ) * k_eff))) =
        β * (p + S_nd - c_fb) * (k_eff / D) ∧
    0 < β * (p + S_nd - c_fb) * (k_eff / D) := by
  push_cast at hsub ⊢
  have hm_le : (m : ℝ) * k_eff ≤ D := by linarith
  unfold bargainedWholesalePrice bottleneckShare
  rw [min_eq_right hm_le, min_eq_right hsub]
  have hdiff :
      (c₀ + β * (c_fb - c₀) + β * (p + S_nd - c_fb) * (1 - (m : ℝ) * k_eff / D)) -
        (c₀ + β * (c_fb - c₀) + β * (p + S_nd - c_fb) * (1 - ((m : ℝ) + 1) * k_eff / D)) =
      β * (p + S_nd - c_fb) * (k_eff / D) := by
    field_simp [hD.ne']
    ring
  have hpos : 0 < β * (p + S_nd - c_fb) * (k_eff / D) :=
    mul_pos (mul_pos hβ (sub_pos.mpr hcfb)) (div_pos hk hD)
  exact ⟨hdiff, hpos⟩

/-- **Theorem 3.7 (Exact Bottleneck Concentration Threshold for Full Spread Extraction):**
Under `0 < β` and `c_fb < p + S_nd`, the bottleneck supplier extracts at least the broker's
entire retail SLA price (`p ≤ w^*(h)`) if and only if `criticalHoldUpShare ≤ h`. -/
theorem full_retail_spread_extraction_iff
    (p S_nd c₀ c_fb β h : ℝ)
    (hβ : 0 < β) (hcfb : c_fb < p + S_nd) :
    p ≤ bargainedWholesalePrice p S_nd c₀ c_fb β h ↔
      criticalHoldUpShare p S_nd c₀ c_fb β ≤ h := by
  unfold bargainedWholesalePrice criticalHoldUpShare
  have hdenom : 0 < β * (p + S_nd - c_fb) := mul_pos hβ (sub_pos.mpr hcfb)
  rw [div_le_iff₀ hdenom]
  constructor <;> intro hle <;> nlinarith

/-- **Theorem 3.8 (Existence Criterion for Interior Full-Spread Hold-Up Trap):**
Assuming positive diversified spread (`c₀ + β * (c_fb - c₀) < p`), the critical spread-extraction
concentration threshold lies inside `(0, 1]` if and only if SLA non-delivery penalty
is at least `((1 - β) / β) * (p - c₀)`. -/
theorem interior_spread_extraction_existence_iff
    (p S_nd c₀ c_fb β : ℝ)
    (hβ0 : 0 < β) (hcfb : c_fb < p + S_nd)
    (hspread : c₀ + β * (c_fb - c₀) < p) :
    (0 < criticalHoldUpShare p S_nd c₀ c_fb β ∧
      criticalHoldUpShare p S_nd c₀ c_fb β ≤ 1) ↔
    ((1 - β) / β) * (p - c₀) ≤ S_nd := by
  unfold criticalHoldUpShare
  have hdenom : 0 < β * (p + S_nd - c_fb) := mul_pos hβ0 (sub_pos.mpr hcfb)
  have hpos : 0 < (p - c₀ - β * (c_fb - c₀)) / (β * (p + S_nd - c_fb)) :=
    div_pos (by linarith) hdenom
  rw [div_le_one hdenom]
  constructor
  · rintro ⟨_, hle⟩
    have hmul : (1 - β) * (p - c₀) ≤ β * S_nd := by nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hβ0]
    linarith
  · intro hS
    refine ⟨hpos, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hβ0] at hS
    nlinarith

/-- **Theorem 3.9 (Maximum Bottleneck Concentration Preserving Dynamic Margin Floor):**
Given fixed overhead `F` and required unit margin floor `mFloor`, bargained broker net profit
meets `mFloor * D` if and only if bottleneck share `h` does not exceed `safeMarginHoldUpShare`. -/
theorem margin_floor_safe_concentration_iff
    (p S_nd c₀ c_fb F D mFloor β h : ℝ)
    (hD : 0 < D) (hβ : 0 < β) (hcfb : c_fb < p + S_nd) :
    mFloor * D ≤ (p - bargainedWholesalePrice p S_nd c₀ c_fb β h) * D - F ↔
      h ≤ safeMarginHoldUpShare p S_nd c₀ c_fb F D mFloor β := by
  unfold bargainedWholesalePrice safeMarginHoldUpShare
  have hdenom : 0 < β * (p + S_nd - c_fb) := mul_pos hβ (sub_pos.mpr hcfb)
  rw [le_div_iff₀ hdenom]
  constructor
  · intro hprof
    have hdiv : mFloor + F / D ≤
        p - (c₀ + β * (c_fb - c₀) + β * (p + S_nd - c_fb) * h) := by
      have hmul : (mFloor + F / D) * D ≤
          (p - (c₀ + β * (c_fb - c₀) + β * (p + S_nd - c_fb) * h)) * D := by
        have hexp : (mFloor + F / D) * D = mFloor * D + F := by
          field_simp [hD.ne']
        linarith
      exact le_of_mul_le_mul_right hmul hD
    nlinarith
  · intro hh
    have hle : mFloor + F / D ≤
        p - (c₀ + β * (c_fb - c₀) + β * (p + S_nd - c_fb) * h) := by nlinarith
    have hmul : (mFloor + F / D) * D ≤
        (p - (c₀ + β * (c_fb - c₀) + β * (p + S_nd - c_fb) * h)) * D :=
      mul_le_mul_of_nonneg_right hle hD.le
    have hexp : (mFloor + F / D) * D = mFloor * D + F := by
      field_simp [hD.ne']
    linarith

/-- **Theorem 3.10 (Indirect Bargaining Contagion from Fallback Capacity Shocks):**
When a physical upstream capacity shock contracts fallback capacity from `K_fb` to
`(1 - ξ) * K_fb` (`0 < K_fb ≤ D`, `0 < ξ ≤ 1`), surviving fallback capacity remains
non-negative (`0 ≤ (1 - ξ) * K_fb`), post-shock bottleneck share remains physical (`h_post ∈ [0, 1]`),
and primary supplier 0's bargained wholesale price strictly jumps by
`β * (p + S_nd - c_fb) * (ξ * K_fb / D) > 0` despite unchanged primary cost `c₀`. -/
theorem fallback_capacity_shock_holdup_contagion
    (p S_nd c₀ c_fb D K_fb ξ β : ℝ)
    (hD : 0 < D) (hK0 : 0 < K_fb) (hKD : K_fb ≤ D)
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hβ : 0 < β) (hcfb : c_fb < p + S_nd) :
    let h_pre := bottleneckShare D K_fb
    let h_post := bottleneckShare D ((1 - ξ) * K_fb)
    0 ≤ (1 - ξ) * K_fb ∧
    0 ≤ h_post ∧ h_post ≤ 1 ∧
    bargainedWholesalePrice p S_nd c₀ c_fb β h_post -
      bargainedWholesalePrice p S_nd c₀ c_fb β h_pre =
        β * (p + S_nd - c_fb) * (ξ * K_fb / D) ∧
    0 < β * (p + S_nd - c_fb) * (ξ * K_fb / D) := by
  dsimp only
  have hpost_nonneg : 0 ≤ (1 - ξ) * K_fb :=
    mul_nonneg (sub_nonneg.mpr hξ1) hK0.le
  have hpost_le : (1 - ξ) * K_fb ≤ D := by
    have hle : (1 - ξ) * K_fb ≤ 1 * K_fb :=
      mul_le_mul_of_nonneg_right (by linarith) hK0.le
    linarith
  have hh_post_0 : 0 ≤ bottleneckShare D ((1 - ξ) * K_fb) := by
    unfold bottleneckShare
    rw [min_eq_right hpost_le]
    have hdiv_le : (1 - ξ) * K_fb / D ≤ 1 := (div_le_one hD).mpr hpost_le
    linarith
  have hh_post_1 : bottleneckShare D ((1 - ξ) * K_fb) ≤ 1 := by
    unfold bottleneckShare
    rw [min_eq_right hpost_le]
    have hdiv_nonneg : 0 ≤ (1 - ξ) * K_fb / D := div_nonneg hpost_nonneg hD.le
    linarith
  refine ⟨hpost_nonneg, hh_post_0, hh_post_1, ?_⟩
  unfold bargainedWholesalePrice bottleneckShare
  rw [min_eq_right hKD, min_eq_right hpost_le]
  have hdiff :
      (c₀ + β * (c_fb - c₀) + β * (p + S_nd - c_fb) * (1 - (1 - ξ) * K_fb / D)) -
        (c₀ + β * (c_fb - c₀) + β * (p + S_nd - c_fb) * (1 - K_fb / D)) =
      β * (p + S_nd - c_fb) * (ξ * K_fb / D) := by
    field_simp [hD.ne']
    ring
  have hpos : 0 < β * (p + S_nd - c_fb) * (ξ * K_fb / D) :=
    mul_pos (mul_pos hβ (sub_pos.mpr hcfb)) (div_pos (mul_pos hξ0 hK0) hD)
  exact ⟨hdiff, hpos⟩

/-- **Theorem 3.11 (Strategic Ex-Ante Standby Reservation as a Hold-Up Defense):**
Under non-negative cost-tier ordering `c₀ ≤ c_fb ≤ p + S_nd` and `0 ≤ K₁ < K₂ ≤ D` (`D > 0`),
joint gains from trade are guaranteed non-negative at both `K₁` and `K₂` (so bilateral
agreement is feasible under the accepted optimal offers `(w_sup, w_brk)`, and at the
zero-surplus boundary the broker's operating payoff `(p - c₀) * D` coincides with
disagreement `d_brk`), and acquiring warm-standby fallback capacity at unit fee `r_fb`
strictly raises ex-ante expected broker net profit when `r_fb < β * (p + S_nd - c_fb)`
and strictly lowers it when `β * (p + S_nd - c_fb) < r_fb`. -/
theorem ex_ante_standby_reservation_holdup_defense
    (p S_nd c₀ c_fb D r_fb β K₁ K₂ : ℝ)
    (hD : 0 < D) (hc₀ : c₀ ≤ c_fb) (hcfb : c_fb ≤ p + S_nd)
    (hK₁ : 0 ≤ K₁) (hK : K₁ < K₂) (hK₂ : K₂ ≤ D) :
    let netProfit := fun K =>
      (p - bargainedWholesalePrice p S_nd c₀ c_fb β (bottleneckShare D K)) * D - r_fb * K
    0 ≤ (p - c₀) * D - brokerDisagreementPayoff p S_nd c_fb D K₁ ∧
    0 ≤ (p - c₀) * D - brokerDisagreementPayoff p S_nd c_fb D K₂ ∧
    (r_fb < β * (p + S_nd - c_fb) → netProfit K₁ < netProfit K₂) ∧
    (β * (p + S_nd - c_fb) < r_fb → netProfit K₂ < netProfit K₁) := by
  dsimp only
  have hK₁D : K₁ ≤ D := le_trans hK.le hK₂
  have hK₂0 : 0 ≤ K₂ := le_trans hK₁ hK.le
  have hsurp₁ : 0 ≤ (p - c₀) * D - brokerDisagreementPayoff p S_nd c_fb D K₁ := by
    unfold brokerDisagreementPayoff
    rw [min_eq_right hK₁D]
    have h1 : 0 ≤ (c_fb - c₀) * K₁ := mul_nonneg (sub_nonneg.mpr hc₀) hK₁
    have h2 : 0 ≤ (p + S_nd - c₀) * (D - K₁) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hK₁D)
    linarith
  have hsurp₂ : 0 ≤ (p - c₀) * D - brokerDisagreementPayoff p S_nd c_fb D K₂ := by
    unfold brokerDisagreementPayoff
    rw [min_eq_right hK₂]
    have h1 : 0 ≤ (c_fb - c₀) * K₂ := mul_nonneg (sub_nonneg.mpr hc₀) hK₂0
    have h2 : 0 ≤ (p + S_nd - c₀) * (D - K₂) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hK₂)
    linarith
  unfold bargainedWholesalePrice bottleneckShare
  rw [min_eq_right hK₁D, min_eq_right hK₂]
  have hdiff :
      ((p - (c₀ + β * (c_fb - c₀) + β * (p + S_nd - c_fb) * (1 - K₂ / D))) * D - r_fb * K₂) -
        ((p - (c₀ + β * (c_fb - c₀) + β * (p + S_nd - c_fb) * (1 - K₁ / D))) * D - r_fb * K₁) =
      (β * (p + S_nd - c_fb) - r_fb) * (K₂ - K₁) := by
    field_simp [hD.ne']
    ring
  have hΔK : 0 < K₂ - K₁ := sub_pos.mpr hK
  refine ⟨hsurp₁, hsurp₂, ?_, ?_⟩
  · intro hlt
    have hpos : 0 < (β * (p + S_nd - c_fb) - r_fb) * (K₂ - K₁) :=
      mul_pos (sub_pos.mpr hlt) hΔK
    linarith
  · intro hgt
    have hneg : (β * (p + S_nd - c_fb) - r_fb) * (K₂ - K₁) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hgt) hΔK
    linarith

/-- **Theorem 3.12 (Dual-Primary Split Eliminates Pivotal SLA Hold-Up):**
In the incomplete-fallback regime `D / 2 ≤ K_fb < D`, single-sourcing `D` from one primary
supplier exposes the broker to positive pivotal concentration `1 - K_fb / D > 0`, whereas
splitting demand `D / 2` across two independent low-cost suppliers gives each tranche full
fallback coverage (`bottleneckShare (D / 2) K_fb = 0`), strictly reducing unit wholesale
cost by `β * (p + S_nd - c_fb) * (1 - K_fb / D) > 0`. -/
theorem dual_primary_split_eliminates_pivotal_holdup
    (p S_nd c₀ c_fb D K_fb β : ℝ)
    (hD : 0 < D) (hlow : D / 2 ≤ K_fb) (hhigh : K_fb < D)
    (hβ : 0 < β) (hcfb : c_fb < p + S_nd) :
    bottleneckShare (D / 2) K_fb = 0 ∧
      0 < bottleneckShare D K_fb ∧
      bargainedWholesalePrice p S_nd c₀ c_fb β (bottleneckShare D K_fb) -
        bargainedWholesalePrice p S_nd c₀ c_fb β (bottleneckShare (D / 2) K_fb) =
          β * (p + S_nd - c_fb) * (1 - K_fb / D) ∧
      0 < β * (p + S_nd - c_fb) * (1 - K_fb / D) := by
  have hhalf_pos : 0 < D / 2 := half_pos hD
  have hsplit_zero : bottleneckShare (D / 2) K_fb = 0 := by
    unfold bottleneckShare
    rw [min_eq_left hlow, div_self hhalf_pos.ne', sub_self]
  have hsingle_val : bottleneckShare D K_fb = 1 - K_fb / D := by
    unfold bottleneckShare
    rw [min_eq_right hhigh.le]
  have h1m : 0 < 1 - K_fb / D := by
    have hlt1 : K_fb / D < 1 := (div_lt_one hD).mpr hhigh
    linarith
  refine ⟨hsplit_zero, ?_, ?_, ?_⟩
  · rw [hsingle_val]
    exact h1m
  · rw [hsplit_zero, hsingle_val]
    unfold bargainedWholesalePrice
    ring
  · exact mul_pos (mul_pos hβ (sub_pos.mpr hcfb)) h1m

end ComputeBrokerageSla
