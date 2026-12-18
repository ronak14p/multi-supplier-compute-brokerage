import ComputeBrokerageSla.MeritOrderRouting
import ComputeBrokerageSla.SlaRiskSharing

namespace ComputeBrokerageSla

/-!
# Competitive Brokerage Margin-Floor Equilibria under Wholesale Shocks

This module formalizes capacity-constrained and switching-cost price competition
among GPU compute brokers facing correlated upstream wholesale price surges and
correlated supplier outages:
1. Pure-strategy existence vs. non-existence across zero-switching-cost
   Bertrand-Edgeworth capacity regimes,
2. Exact ceiling-pair and symmetric pure-strategy equilibrium frontier under
   enterprise migration switching costs,
3. Closed-form on-support and globally extended mixed-strategy price CDF,
   winning/residual demand expectation link, margin floor, dispersion width,
   and pointwise support indifference under zero switching costs,
4. Correlated multi-homing outage erosion, intermediate-regime equilibrium
   solvency, and default spillover contagion cascades.
-/

/-- Demand served by broker `i` in symmetric capacity-constrained Bertrand-Edgeworth
competition with reservation ceiling `vBar`, market size `M`, and per-broker capacity `K`. -/
noncomputable def bertrandEdgeworthDemand (vBar M K p_i p_j : ℝ) : ℝ :=
  if vBar < p_i then 0
  else if p_i < p_j ∨ vBar < p_j then min K M
  else if p_i = p_j then min K (M / 2)
  else min K (max 0 (M - K))

/-- Operating profit of broker `i` at effective unit cost `cTilde`. -/
noncomputable def bertrandEdgeworthProfit (vBar M K cTilde p_i p_j : ℝ) : ℝ :=
  (p_i - cTilde) * bertrandEdgeworthDemand vBar M K p_i p_j

/-- Pure-strategy Nash equilibrium of the Bertrand-Edgeworth brokerage game
against arbitrary price deviations across `ℝ`. -/
def IsPureBertrandEdgeworthNE (vBar M K cTilde p₁ p₂ : ℝ) : Prop :=
  (∀ p₁' : ℝ, bertrandEdgeworthProfit vBar M K cTilde p₁' p₂ ≤
    bertrandEdgeworthProfit vBar M K cTilde p₁ p₂) ∧
  (∀ p₂' : ℝ, bertrandEdgeworthProfit vBar M K cTilde p₂' p₁ ≤
    bertrandEdgeworthProfit vBar M K cTilde p₂ p₁)

/-- Demand served by broker `i` under enterprise migration switching cost `σ > 0`
starting from symmetric incumbent client bases `M / 2`: demand vanishes above the
reservation ceiling (`vBar < p_i`), prioritizes capturing reachable market capacity
`min K M` whenever the rival prices above ceiling (`vBar < p_j`) or `p_i ≤ p_j - σ`,
leaves residual `M - min K M` when poached (`p_j ≤ p_i - σ`), and retains `M / 2`
inside the inertial band `|p_i - p_j| < σ`. -/
noncomputable def switchingCostDemand (vBar M K σ p_i p_j : ℝ) : ℝ :=
  if vBar < p_i then 0
  else if vBar < p_j ∨ p_i ≤ p_j - σ then min K M
  else if p_j ≤ p_i - σ then M - min K M
  else M / 2

/-- Operating profit of broker `i` under enterprise switching cost `σ`. -/
noncomputable def switchingCostProfit (vBar M K cTilde σ p_i p_j : ℝ) : ℝ :=
  (p_i - cTilde) * switchingCostDemand vBar M K σ p_i p_j

/-- Pure-strategy Nash equilibrium under enterprise switching cost `σ`. -/
def IsPureSwitchingCostNE (vBar M K cTilde σ p₁ p₂ : ℝ) : Prop :=
  (∀ p₁' : ℝ, switchingCostProfit vBar M K cTilde σ p₁' p₂ ≤
    switchingCostProfit vBar M K cTilde σ p₁ p₂) ∧
  (∀ p₂' : ℝ, switchingCostProfit vBar M K cTilde σ p₂' p₁ ≤
    switchingCostProfit vBar M K cTilde σ p₂ p₁)

/-- Intermediate-regime (`σ = 0`, `M / 2 < K < M`, `cTilde < vBar`) expected operating
profit expression `(vBar - cTilde) * (M - K)`. -/
def mixedEquilibriumProfit (vBar M K cTilde : ℝ) : ℝ :=
  (vBar - cTilde) * (M - K)

/-- Lower support margin floor `p_min` of the zero-switching-cost intermediate-capacity
(`M / 2 < K < M`, `cTilde < vBar`) symmetric mixed-strategy equilibrium. -/
noncomputable def mixedLowerPrice (vBar M K cTilde : ℝ) : ℝ :=
  cTilde + (vBar - cTilde) * ((M - K) / K)

/-- Price and margin dispersion width `vBar - p_min` in the intermediate-capacity
(`M / 2 < K < M`, `cTilde < vBar`) zero-switching-cost mixed equilibrium. -/
noncomputable def mixedPriceDispersion (vBar M K cTilde : ℝ) : ℝ :=
  vBar - mixedLowerPrice vBar M K cTilde

/-- On-support rational formula for the symmetric equilibrium cumulative price
distribution `G(p)` over `[mixedLowerPrice, vBar]`. -/
noncomputable def mixedEquilibriumCDF (vBar M K cTilde p : ℝ) : ℝ :=
  ((p - cTilde) * K - (vBar - cTilde) * (M - K)) / ((p - cTilde) * (2 * K - M))

/-- Globally extended cumulative price distribution `G_bar(p)` across `ℝ`, equal to `0`
below `mixedLowerPrice`, `mixedEquilibriumCDF` on `(mixedLowerPrice, vBar)`, and `1`
at and above `vBar`. -/
noncomputable def mixedEquilibriumGlobalCDF (vBar M K cTilde p : ℝ) : ℝ :=
  if p ≤ mixedLowerPrice vBar M K cTilde then 0
  else if vBar ≤ p then 1
  else mixedEquilibriumCDF vBar M K cTilde p

/-- Pointwise expected operating profit of pricing at `p` against an atomless rival
price draw governed by `mixedEquilibriumGlobalCDF`. -/
noncomputable def mixedExpectedProfitAgainstCDF (vBar M K cTilde p : ℝ) : ℝ :=
  if vBar < p then 0
  else if p < mixedLowerPrice vBar M K cTilde then (p - cTilde) * K
  else (p - cTilde) *
    ((1 - mixedEquilibriumCDF vBar M K cTilde p) * K +
      mixedEquilibriumCDF vBar M K cTilde p * (M - K))

/-- Joint simultaneous outage probability of two Bernoulli(`π`) suppliers with Pearson
outage correlation `ρ ∈ [0, 1]`. -/
def correlatedJointOutageProb (π ρ : ℝ) : ℝ :=
  π ^ 2 + ρ * π * (1 - π)

/-- Effective expected unit cost of dual-homing failover under upstream price surge `δ`
and inter-supplier outage correlation `ρ`. -/
def correlatedFailoverUnitCost (w δ r₂ π φ w₂ ρ S : ℝ) : ℝ :=
  w + δ + r₂ + π * (φ + w₂) + correlatedJointOutageProb π ρ * S

/-- Non-negativity of `bertrandEdgeworthDemand` whenever `0 ≤ M` and `0 ≤ K`. -/
lemma bertrandEdgeworthDemand_nonneg (vBar M K p_i p_j : ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) :
    0 ≤ bertrandEdgeworthDemand vBar M K p_i p_j := by
  unfold bertrandEdgeworthDemand
  split_ifs
  · exact le_rfl
  · exact le_min hK hM
  · exact le_min hK (by linarith)
  · exact le_min hK (le_max_left 0 (M - K))

/-- **Theorem 4.1 (Slack-Capacity Bertrand Margin Compression):**
When each broker's upstream capacity covers the entire market (`0 < M ≤ K`) and switching
costs vanish, marginal-cost pricing `(cTilde, cTilde)` is a pure-strategy Nash equilibrium
yielding zero operating profit and strict net loss `-F < 0` under positive fixed overhead `F`. -/
theorem abundant_capacity_bertrand_zero_margin
    (vBar M K cTilde F : ℝ)
    (hM : 0 < M) (hMK : M ≤ K) (hcv : cTilde ≤ vBar) (hF : 0 < F) :
    IsPureBertrandEdgeworthNE vBar M K cTilde cTilde cTilde ∧
      bertrandEdgeworthDemand vBar M K cTilde cTilde = M / 2 ∧
      bertrandEdgeworthProfit vBar M K cTilde cTilde cTilde = 0 ∧
      bertrandEdgeworthProfit vBar M K cTilde cTilde cTilde - F < 0 := by
  have hdem : bertrandEdgeworthDemand vBar M K cTilde cTilde = M / 2 := by
    unfold bertrandEdgeworthDemand
    rw [if_neg (not_lt.mpr hcv), if_neg (by rintro (h1 | h2) <;> linarith),
      if_pos rfl, min_eq_right (by linarith)]
  have hzero : bertrandEdgeworthProfit vBar M K cTilde cTilde cTilde = 0 := by
    unfold bertrandEdgeworthProfit
    rw [sub_self, zero_mul]
  have hbr : ∀ p' : ℝ, bertrandEdgeworthProfit vBar M K cTilde p' cTilde ≤ 0 := by
    intro p'
    unfold bertrandEdgeworthProfit
    rcases lt_trichotomy p' cTilde with hlt | heq | hgt
    · have hd : 0 ≤ bertrandEdgeworthDemand vBar M K p' cTilde :=
        bertrandEdgeworthDemand_nonneg vBar M K p' cTilde hM.le (le_trans hM.le hMK)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hd
    · rw [heq, sub_self, zero_mul]
    · unfold bertrandEdgeworthDemand
      by_cases hv : vBar < p'
      · rw [if_pos hv, mul_zero]
      · rw [if_neg hv]
        have hnot1 : ¬(p' < cTilde ∨ vBar < cTilde) := by
          rintro (h1 | h2) <;> linarith
        have hnot2 : ¬(p' = cTilde) := hgt.ne'
        rw [if_neg hnot1, if_neg hnot2]
        have hmax : max 0 (M - K) = 0 := max_eq_left (by linarith)
        rw [hmax, min_eq_right (le_trans hM.le hMK), mul_zero]
  refine ⟨⟨?_, ?_⟩, hdem, hzero, by linarith⟩
  · intro p₁'; rw [hzero]; exact hbr p₁'
  · intro p₂'; rw [hzero]; exact hbr p₂'

/-- **Theorem 4.2 (Scarce-Capacity Pure Margin-Floor Equilibrium):**
When total industry capacity cannot exceed market demand (`0 < K ≤ M / 2`) and `cTilde < vBar`,
reservation-ceiling pricing `(vBar, vBar)` is a pure-strategy Nash equilibrium in which each
broker sells full capacity `K` at positive operating profit `(vBar - cTilde) * K > 0`. -/
theorem scarce_capacity_monopoly_floor_equilibrium
    (vBar M K cTilde : ℝ)
    (hK : 0 < K) (hKM : K ≤ M / 2) (hcv : cTilde < vBar) :
    IsPureBertrandEdgeworthNE vBar M K cTilde vBar vBar ∧
      bertrandEdgeworthProfit vBar M K cTilde vBar vBar = (vBar - cTilde) * K ∧
      0 < (vBar - cTilde) * K := by
  have hM : 0 < M := by linarith
  have hval : bertrandEdgeworthProfit vBar M K cTilde vBar vBar = (vBar - cTilde) * K := by
    unfold bertrandEdgeworthProfit bertrandEdgeworthDemand
    rw [if_neg (lt_irrefl vBar),
      if_neg (by rintro (h1 | h2) <;> exact lt_irrefl vBar ‹_›),
      if_pos rfl]
    rw [min_eq_left hKM]
  have hd_le_K : ∀ p' : ℝ, bertrandEdgeworthDemand vBar M K p' vBar ≤ K := by
    intro p'
    unfold bertrandEdgeworthDemand
    split_ifs
    · exact hK.le
    · exact min_le_left K M
    · exact min_le_left K (M / 2)
    · exact min_le_left K (max 0 (M - K))
  have hbr : ∀ p' : ℝ, bertrandEdgeworthProfit vBar M K cTilde p' vBar ≤ (vBar - cTilde) * K := by
    intro p'
    by_cases hv : vBar < p'
    · unfold bertrandEdgeworthProfit bertrandEdgeworthDemand
      rw [if_pos hv, mul_zero]
      exact mul_nonneg (sub_nonneg.mpr hcv.le) hK.le
    · have hv' : p' ≤ vBar := not_lt.mp hv
      by_cases hc : p' ≤ cTilde
      · unfold bertrandEdgeworthProfit
        have hd0 := bertrandEdgeworthDemand_nonneg vBar M K p' vBar hM.le hK.le
        have hnp : (p' - cTilde) * bertrandEdgeworthDemand vBar M K p' vBar ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) hd0
        have hpos : 0 ≤ (vBar - cTilde) * K := mul_nonneg (sub_nonneg.mpr hcv.le) hK.le
        linarith
      · have hc' : cTilde < p' := not_le.mp hc
        unfold bertrandEdgeworthProfit
        have hd0 := bertrandEdgeworthDemand_nonneg vBar M K p' vBar hM.le hK.le
        exact mul_le_mul (by linarith) (hd_le_K p') hd0 (by linarith)
  refine ⟨⟨?_, ?_⟩, hval, mul_pos (sub_pos.mpr hcv) hK⟩
  · intro p₁'; rw [hval]; exact hbr p₁'
  · intro p₂'; rw [hval]; exact hbr p₂'

/-- **Theorem 4.3 (Non-Existence of Pure-Strategy Equilibrium in Intermediate Capacity):**
In the Bertrand-Edgeworth intermediate-capacity regime (`M / 2 < K < M`, `0 < M`, `cTilde < vBar`),
no price pair `(p₁, p₂) ∈ ℝ × ℝ` constitutes a pure-strategy Nash equilibrium. -/
theorem bertrand_edgeworth_no_pure_equilibrium
    (vBar M K cTilde p₁ p₂ : ℝ)
    (hM : 0 < M) (hlow : M / 2 < K) (hhigh : K < M) (hcv : cTilde < vBar) :
    ¬ IsPureBertrandEdgeworthNE vBar M K cTilde p₁ p₂ := by
  intro ⟨hbr1, hbr2⟩
  have hK : 0 < K := by linarith
  have hMK : 0 < M - K := sub_pos.mpr hhigh
  have hvBar_lb : ∀ pj : ℝ,
      (vBar - cTilde) * (M - K) ≤ bertrandEdgeworthProfit vBar M K cTilde vBar pj := by
    intro pj
    unfold bertrandEdgeworthProfit bertrandEdgeworthDemand
    rw [if_neg (lt_irrefl vBar)]
    have hge : M - K ≤ if vBar < pj ∨ vBar < pj then min K M
        else if vBar = pj then min K (M / 2)
        else min K (max 0 (M - K)) := by
      split_ifs
      · rw [min_eq_left hhigh.le]; linarith
      · rw [min_eq_right hlow.le]; linarith
      · rw [max_eq_right hMK.le, min_eq_right (by linarith)]
    exact mul_le_mul_of_nonneg_left hge (sub_nonneg.mpr hcv.le)
  have hmin_pos : 0 < (vBar - cTilde) * (M - K) := mul_pos (sub_pos.mpr hcv) hMK
  have hp1_prof_pos : 0 < bertrandEdgeworthProfit vBar M K cTilde p₁ p₂ :=
    lt_of_lt_of_le hmin_pos (le_trans (hvBar_lb p₂) (hbr1 vBar))
  have hp2_prof_pos : 0 < bertrandEdgeworthProfit vBar M K cTilde p₂ p₁ :=
    lt_of_lt_of_le hmin_pos (le_trans (hvBar_lb p₁) (hbr2 vBar))
  have hp1_le_v : p₁ ≤ vBar := by
    by_contra hgt
    have hgt' : vBar < p₁ := not_le.mp hgt
    unfold bertrandEdgeworthProfit bertrandEdgeworthDemand at hp1_prof_pos
    rw [if_pos hgt', mul_zero] at hp1_prof_pos
    exact lt_irrefl 0 hp1_prof_pos
  have hp2_le_v : p₂ ≤ vBar := by
    by_contra hgt
    have hgt' : vBar < p₂ := not_le.mp hgt
    unfold bertrandEdgeworthProfit bertrandEdgeworthDemand at hp2_prof_pos
    rw [if_pos hgt', mul_zero] at hp2_prof_pos
    exact lt_irrefl 0 hp2_prof_pos
  have hp1_gt_c : cTilde < p₁ := by
    by_contra hle
    have hle' : p₁ ≤ cTilde := not_lt.mp hle
    have hd := bertrandEdgeworthDemand_nonneg vBar M K p₁ p₂ hM.le hK.le
    have hnp : bertrandEdgeworthProfit vBar M K cTilde p₁ p₂ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hd
    linarith
  have hp2_gt_c : cTilde < p₂ := by
    by_contra hle
    have hle' : p₂ ≤ cTilde := not_lt.mp hle
    have hd := bertrandEdgeworthDemand_nonneg vBar M K p₂ p₁ hM.le hK.le
    have hnp : bertrandEdgeworthProfit vBar M K cTilde p₂ p₁ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hd
    linarith
  rcases lt_trichotomy p₁ p₂ with hlt | heq | hgt
  · let p₁' := (p₁ + p₂) / 2
    have hdev := hbr1 p₁'
    have hp1'_le_v : p₁' ≤ vBar := by dsimp only [p₁']; linarith
    have hp1'_lt_p2 : p₁' < p₂ := by dsimp only [p₁']; linarith
    have hcur : bertrandEdgeworthProfit vBar M K cTilde p₁ p₂ = (p₁ - cTilde) * K := by
      unfold bertrandEdgeworthProfit bertrandEdgeworthDemand
      rw [if_neg (not_lt.mpr hp1_le_v), if_pos (Or.inl hlt), min_eq_left hhigh.le]
    have hnew : bertrandEdgeworthProfit vBar M K cTilde p₁' p₂ = (p₁' - cTilde) * K := by
      unfold bertrandEdgeworthProfit bertrandEdgeworthDemand
      rw [if_neg (not_lt.mpr hp1'_le_v), if_pos (Or.inl hp1'_lt_p2), min_eq_left hhigh.le]
    rw [hcur, hnew] at hdev
    have hstrict : (p₁ - cTilde) * K < (p₁' - cTilde) * K :=
      mul_lt_mul_of_pos_right (by dsimp only [p₁']; linarith) hK
    linarith
  · subst heq
    let p₁' := cTilde + (p₁ - cTilde) * ((K + M / 2) / (2 * K))
    have hdev := hbr1 p₁'
    have hfrac_lt : (K + M / 2) / (2 * K) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hp1'_lt_p1 : p₁' < p₁ := by
      dsimp only [p₁']
      have hmul : (p₁ - cTilde) * ((K + M / 2) / (2 * K)) < (p₁ - cTilde) * 1 :=
        mul_lt_mul_of_pos_left hfrac_lt (sub_pos.mpr hp1_gt_c)
      linarith
    have hp1'_le_v : p₁' ≤ vBar := le_trans hp1'_lt_p1.le hp1_le_v
    have hcur : bertrandEdgeworthProfit vBar M K cTilde p₁ p₁ = (p₁ - cTilde) * (M / 2) := by
      unfold bertrandEdgeworthProfit bertrandEdgeworthDemand
      rw [if_neg (not_lt.mpr hp1_le_v),
        if_neg (by rintro (h1 | h2) <;> linarith),
        if_pos rfl, min_eq_right hlow.le]
    have hnew : bertrandEdgeworthProfit vBar M K cTilde p₁' p₁ = (p₁' - cTilde) * K := by
      unfold bertrandEdgeworthProfit bertrandEdgeworthDemand
      rw [if_neg (not_lt.mpr hp1'_le_v), if_pos (Or.inl hp1'_lt_p1), min_eq_left hhigh.le]
    rw [hcur, hnew] at hdev
    have hnew_val : (p₁' - cTilde) * K = (p₁ - cTilde) * ((K + M / 2) / 2) := by
      dsimp only [p₁']
      field_simp [hK.ne']
      ring
    rw [hnew_val] at hdev
    have hstrict : (p₁ - cTilde) * (M / 2) < (p₁ - cTilde) * ((K + M / 2) / 2) :=
      mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hp1_gt_c)
    linarith
  · let p₂' := (p₂ + p₁) / 2
    have hdev := hbr2 p₂'
    have hp2'_le_v : p₂' ≤ vBar := by dsimp only [p₂']; linarith
    have hp2'_lt_p1 : p₂' < p₁ := by dsimp only [p₂']; linarith
    have hcur : bertrandEdgeworthProfit vBar M K cTilde p₂ p₁ = (p₂ - cTilde) * K := by
      unfold bertrandEdgeworthProfit bertrandEdgeworthDemand
      rw [if_neg (not_lt.mpr hp2_le_v), if_pos (Or.inl hgt), min_eq_left hhigh.le]
    have hnew : bertrandEdgeworthProfit vBar M K cTilde p₂' p₁ = (p₂' - cTilde) * K := by
      unfold bertrandEdgeworthProfit bertrandEdgeworthDemand
      rw [if_neg (not_lt.mpr hp2'_le_v), if_pos (Or.inl hp2'_lt_p1), min_eq_left hhigh.le]
    rw [hcur, hnew] at hdev
    have hstrict : (p₂ - cTilde) * K < (p₂' - cTilde) * K :=
      mul_lt_mul_of_pos_right (by dsimp only [p₂']; linarith) hK
    linarith

/-- **Theorem 4.4 (Ceiling-Pair and Symmetric Pure-Equilibrium Frontier under Switching Costs):**
With positive workload switching cost `σ > 0` and reachable poaching capacity
`KBar = min K M > M / 2`, reservation-ceiling pricing `(vBar, vBar)` is a pure-strategy
Nash equilibrium if and only if `(KBar - M / 2) * (vBar - cTilde) ≤ σ * KBar`, every
other symmetric pair `(p, p)` with `p ≠ vBar` (both `p < vBar` and `vBar < p`) fails to be
a pure-strategy Nash equilibrium, and hence a symmetric pure-strategy Nash equilibrium
exists across `ℝ` if and only if `(KBar - M / 2) * (vBar - cTilde) ≤ σ * KBar`. -/
theorem switching_cost_pure_equilibrium_iff
    (vBar M K cTilde σ : ℝ)
    (hM : 0 < M) (hσ : 0 < σ) (hcv : cTilde < vBar)
    (hKBar : M / 2 < min K M) :
    (IsPureSwitchingCostNE vBar M K cTilde σ vBar vBar ↔
      (min K M - M / 2) * (vBar - cTilde) ≤ σ * min K M) ∧
    (∀ p : ℝ, p ≠ vBar →
      ¬ IsPureSwitchingCostNE vBar M K cTilde σ p p) ∧
    ((∃ p : ℝ, IsPureSwitchingCostNE vBar M K cTilde σ p p) ↔
      (min K M - M / 2) * (vBar - cTilde) ≤ σ * min K M) := by
  set KBar := min K M
  have hKBar_pos : 0 < KBar := by linarith
  have hval : switchingCostProfit vBar M K cTilde σ vBar vBar = (vBar - cTilde) * (M / 2) := by
    unfold switchingCostProfit switchingCostDemand
    rw [if_neg (lt_irrefl vBar), if_neg (by rintro (h1 | h2) <;> linarith),
      if_neg (by linarith)]
  have hceil_iff :
      IsPureSwitchingCostNE vBar M K cTilde σ vBar vBar ↔
        (KBar - M / 2) * (vBar - cTilde) ≤ σ * KBar := by
    constructor
    · rintro ⟨hbr1, _⟩
      have hpoach := hbr1 (vBar - σ)
      rw [hval] at hpoach
      unfold switchingCostProfit switchingCostDemand at hpoach
      rw [if_neg (by linarith), if_pos (Or.inr le_rfl)] at hpoach
      change (vBar - σ - cTilde) * KBar ≤ (vBar - cTilde) * (M / 2) at hpoach
      nlinarith
    · intro hcond
      have hbr : ∀ p' : ℝ,
          switchingCostProfit vBar M K cTilde σ p' vBar ≤ (vBar - cTilde) * (M / 2) := by
        intro p'
        unfold switchingCostProfit switchingCostDemand
        by_cases hv : vBar < p'
        · rw [if_pos hv, mul_zero]
          exact mul_nonneg (sub_nonneg.mpr hcv.le) (by linarith)
        · rw [if_neg hv]
          have hv' : p' ≤ vBar := not_lt.mp hv
          by_cases hpoach : p' ≤ vBar - σ
          · rw [if_pos (Or.inr hpoach)]
            change (p' - cTilde) * KBar ≤ (vBar - cTilde) * (M / 2)
            have h1 : (p' - cTilde) * KBar ≤ (vBar - σ - cTilde) * KBar :=
              mul_le_mul_of_nonneg_right (by linarith) hKBar_pos.le
            nlinarith
          · rw [if_neg (by rintro (h1 | h2) <;> linarith)]
            rw [if_neg (by linarith)]
            exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      exact ⟨fun p₁' => by rw [hval]; exact hbr p₁', fun p₂' => by rw [hval]; exact hbr p₂'⟩
  have hsym_excl : ∀ p : ℝ, p ≠ vBar → ¬ IsPureSwitchingCostNE vBar M K cTilde σ p p := by
    intro p hpne ⟨hbr1, _⟩
    rcases lt_or_gt_of_ne hpne with hpv | hvlt
    · set p' := min vBar (p + σ / 2)
      have hdev := hbr1 p'
      have hp_lt_p' : p < p' := lt_min hpv (by linarith)
      have hp'_le_v : p' ≤ vBar := min_le_left vBar (p + σ / 2)
      have hp'_le_ps : p' ≤ p + σ / 2 := min_le_right vBar (p + σ / 2)
      have hcur : switchingCostProfit vBar M K cTilde σ p p = (p - cTilde) * (M / 2) := by
        unfold switchingCostProfit switchingCostDemand
        rw [if_neg (not_lt.mpr hpv.le), if_neg (by rintro (h1 | h2) <;> linarith),
          if_neg (by linarith)]
      have hnew : switchingCostProfit vBar M K cTilde σ p' p = (p' - cTilde) * (M / 2) := by
        unfold switchingCostProfit switchingCostDemand
        rw [if_neg (not_lt.mpr hp'_le_v), if_neg (by rintro (h1 | h2) <;> linarith),
          if_neg (by linarith)]
      rw [hcur, hnew] at hdev
      have hstrict : (p - cTilde) * (M / 2) < (p' - cTilde) * (M / 2) :=
        mul_lt_mul_of_pos_right (by linarith) (by linarith)
      linarith
    · have hdev := hbr1 vBar
      have hcur : switchingCostProfit vBar M K cTilde σ p p = 0 := by
        unfold switchingCostProfit switchingCostDemand
        rw [if_pos hvlt, mul_zero]
      have hnew : switchingCostProfit vBar M K cTilde σ vBar p = (vBar - cTilde) * KBar := by
        unfold switchingCostProfit switchingCostDemand
        rw [if_neg (lt_irrefl vBar), if_pos (Or.inl hvlt)]
      rw [hcur, hnew] at hdev
      have hpos : 0 < (vBar - cTilde) * KBar := mul_pos (sub_pos.mpr hcv) hKBar_pos
      linarith
  refine ⟨hceil_iff, hsym_excl, ?_⟩
  constructor
  · rintro ⟨p, hp⟩
    by_cases heq : p = vBar
    · subst heq; exact hceil_iff.mp hp
    · exfalso; exact hsym_excl p heq hp
  · intro hcond
    exact ⟨vBar, hceil_iff.mpr hcond⟩

/-- **Theorem 4.5 (Mixed-Strategy Margin Floor, Support Bounds, and Dispersion Spread):**
In the Bertrand-Edgeworth regime (`0 < M`, `M / 2 < K < M`, `cTilde < vBar`), equilibrium
expected profit is strictly positive, the lower price support `mixedLowerPrice` lies strictly
inside `(cTilde, vBar)`, and price dispersion equals `(vBar - cTilde) * ((2 * K - M) / K) > 0`. -/
theorem mixed_equilibrium_support_and_dispersion
    (vBar M K cTilde : ℝ)
    (hlow : M / 2 < K) (hhigh : K < M) (hcv : cTilde < vBar) :
    0 < mixedEquilibriumProfit vBar M K cTilde ∧
      cTilde < mixedLowerPrice vBar M K cTilde ∧
      mixedLowerPrice vBar M K cTilde < vBar ∧
      mixedPriceDispersion vBar M K cTilde = (vBar - cTilde) * ((2 * K - M) / K) ∧
      0 < mixedPriceDispersion vBar M K cTilde := by
  have hK : 0 < K := by
    by_contra hle
    have hle' : K ≤ 0 := not_lt.mp hle
    linarith
  have hMK : 0 < M - K := sub_pos.mpr hhigh
  have h2KM : 0 < 2 * K - M := by linarith
  have hvc : 0 < vBar - cTilde := sub_pos.mpr hcv
  unfold mixedEquilibriumProfit mixedPriceDispersion mixedLowerPrice
  have hdisp_eq :
      vBar - (cTilde + (vBar - cTilde) * ((M - K) / K)) =
        (vBar - cTilde) * ((2 * K - M) / K) := by
    field_simp [hK.ne']
    ring
  have hdisp_pos : 0 < (vBar - cTilde) * ((2 * K - M) / K) :=
    mul_pos hvc (div_pos h2KM hK)
  have hlow_gt : cTilde < cTilde + (vBar - cTilde) * ((M - K) / K) := by
    have hpos : 0 < (vBar - cTilde) * ((M - K) / K) := mul_pos hvc (div_pos hMK hK)
    linarith
  refine ⟨mul_pos hvc hMK, hlow_gt, by linarith, hdisp_eq, by linarith⟩

/-- **Theorem 4.6 (Constructive Validity and Strict Monotonicity of Equilibrium Mixed CDF):**
In the Bertrand-Edgeworth regime (`M / 2 < K < M`, `cTilde < vBar`), `mixedEquilibriumCDF`
satisfies `G(mixedLowerPrice) = 0`, `G(vBar) = 1`, `G(p) ∈ [0, 1]`, and strict monotonicity
across the entire equilibrium price support `[mixedLowerPrice, vBar]`. -/
theorem mixed_equilibrium_cdf_valid_and_strict_mono
    (vBar M K cTilde : ℝ)
    (hlow : M / 2 < K) (hhigh : K < M) (hcv : cTilde < vBar) :
    mixedEquilibriumCDF vBar M K cTilde (mixedLowerPrice vBar M K cTilde) = 0 ∧
    mixedEquilibriumCDF vBar M K cTilde vBar = 1 ∧
    (∀ p : ℝ, mixedLowerPrice vBar M K cTilde ≤ p → p ≤ vBar →
      0 ≤ mixedEquilibriumCDF vBar M K cTilde p ∧
        mixedEquilibriumCDF vBar M K cTilde p ≤ 1) ∧
    (∀ p₁ p₂ : ℝ, mixedLowerPrice vBar M K cTilde ≤ p₁ → p₁ < p₂ → p₂ ≤ vBar →
      mixedEquilibriumCDF vBar M K cTilde p₁ < mixedEquilibriumCDF vBar M K cTilde p₂) := by
  have hsupp := mixed_equilibrium_support_and_dispersion vBar M K cTilde hlow hhigh hcv
  have hK : 0 < K := by
    by_contra hle; have hle' : K ≤ 0 := not_lt.mp hle; linarith
  have h2KM : 0 < 2 * K - M := by linarith
  have hMK : 0 < M - K := sub_pos.mpr hhigh
  have hvc : 0 < vBar - cTilde := sub_pos.mpr hcv
  have hG0 : mixedEquilibriumCDF vBar M K cTilde (mixedLowerPrice vBar M K cTilde) = 0 := by
    unfold mixedEquilibriumCDF mixedLowerPrice
    have hnum :
        (cTilde + (vBar - cTilde) * ((M - K) / K) - cTilde) * K -
          (vBar - cTilde) * (M - K) = 0 := by
      field_simp [hK.ne']
      ring
    rw [hnum, zero_div]
  have hG1 : mixedEquilibriumCDF vBar M K cTilde vBar = 1 := by
    unfold mixedEquilibriumCDF
    have hnum :
        (vBar - cTilde) * K - (vBar - cTilde) * (M - K) =
          (vBar - cTilde) * (2 * K - M) := by ring
    have hden_ne : (vBar - cTilde) * (2 * K - M) ≠ 0 := (mul_pos hvc h2KM).ne'
    rw [hnum, div_self hden_ne]
  have hmono : ∀ p₁ p₂ : ℝ, mixedLowerPrice vBar M K cTilde ≤ p₁ → p₁ < p₂ → p₂ ≤ vBar →
      mixedEquilibriumCDF vBar M K cTilde p₁ < mixedEquilibriumCDF vBar M K cTilde p₂ := by
    intro p₁ p₂ hp1 hp12 _hp2
    have hp1c : 0 < p₁ - cTilde := sub_pos.mpr (lt_of_lt_of_le hsupp.2.1 hp1)
    have hp2c : 0 < p₂ - cTilde := lt_trans hp1c (by linarith)
    have hd1 : 0 < (p₁ - cTilde) * (2 * K - M) := mul_pos hp1c h2KM
    have hd2 : 0 < (p₂ - cTilde) * (2 * K - M) := mul_pos hp2c h2KM
    unfold mixedEquilibriumCDF
    rw [div_lt_div_iff₀ hd1 hd2]
    have hdiff :
        ((p₂ - cTilde) * K - (vBar - cTilde) * (M - K)) * ((p₁ - cTilde) * (2 * K - M)) -
          ((p₁ - cTilde) * K - (vBar - cTilde) * (M - K)) * ((p₂ - cTilde) * (2 * K - M)) =
        (vBar - cTilde) * (M - K) * (2 * K - M) * (p₂ - p₁) := by
      ring
    have hpos : 0 < (vBar - cTilde) * (M - K) * (2 * K - M) * (p₂ - p₁) :=
      mul_pos (mul_pos (mul_pos hvc hMK) h2KM) (sub_pos.mpr hp12)
    linarith
  refine ⟨hG0, hG1, ?_, hmono⟩
  intro p hplow hphigh
  constructor
  · rcases eq_or_lt_of_le hplow with rfl | hlt
    · rw [hG0]
    · rw [← hG0]
      exact (hmono (mixedLowerPrice vBar M K cTilde) p le_rfl hlt hphigh).le
  · rcases eq_or_lt_of_le hphigh with rfl | hlt
    · rw [hG1]
    · rw [← hG1]
      exact (hmono p vBar hplow hlt le_rfl).le

/-- **Theorem 4.7 (Global Mixed CDF Extension and Winning/Residual Demand Expectation Link):**
In the zero-switching-cost intermediate-capacity regime (`M / 2 < K < M`, `cTilde < vBar`),
`mixedEquilibriumGlobalCDF` maps all of `ℝ` into `[0, 1]`, is non-decreasing across `ℝ`,
vanishes on `(-∞, mixedLowerPrice]`, equals `1` on `[vBar, ∞)`, and connects
`bertrandEdgeworthProfit` non-vacuously to `mixedExpectedProfitAgainstCDF` across all of `ℝ`:
(i) for `p > vBar`, actual profit vanishes against every rival price;
(ii) at the ceiling `p = vBar` (where `G_bar(vBar) = 1` and zero tie mass excludes `p_j = vBar`),
actual profit against every strictly cheaper rival price `p_lose < vBar` equals the residual
payoff `mixedExpectedProfitAgainstCDF vBar M K cTilde vBar`; and
(iii) for every `p < vBar`, weighting winning-branch profit (`p < p_win ≤ vBar`) by `1 - G_bar(p)`
and residual-branch profit (`p_lose < p`) by `G_bar(p)` yields
`mixedExpectedProfitAgainstCDF vBar M K cTilde p`. -/
theorem mixed_global_cdf_and_demand_expectation
    (vBar M K cTilde : ℝ)
    (hlow : M / 2 < K) (hhigh : K < M) (hcv : cTilde < vBar) :
    (∀ p : ℝ, 0 ≤ mixedEquilibriumGlobalCDF vBar M K cTilde p ∧
      mixedEquilibriumGlobalCDF vBar M K cTilde p ≤ 1) ∧
    (∀ p₁ p₂ : ℝ, p₁ ≤ p₂ →
      mixedEquilibriumGlobalCDF vBar M K cTilde p₁ ≤
        mixedEquilibriumGlobalCDF vBar M K cTilde p₂) ∧
    (∀ p p_any : ℝ, vBar < p →
      bertrandEdgeworthProfit vBar M K cTilde p p_any =
        mixedExpectedProfitAgainstCDF vBar M K cTilde p) ∧
    (∀ p_lose : ℝ, p_lose < vBar →
      bertrandEdgeworthProfit vBar M K cTilde vBar p_lose =
        mixedExpectedProfitAgainstCDF vBar M K cTilde vBar) ∧
    (∀ p p_win p_lose : ℝ, p < vBar → p < p_win → p_win ≤ vBar → p_lose < p →
      (1 - mixedEquilibriumGlobalCDF vBar M K cTilde p) *
          bertrandEdgeworthProfit vBar M K cTilde p p_win +
        mixedEquilibriumGlobalCDF vBar M K cTilde p *
          bertrandEdgeworthProfit vBar M K cTilde p p_lose =
        mixedExpectedProfitAgainstCDF vBar M K cTilde p) := by
  have hsupp := mixed_equilibrium_support_and_dispersion vBar M K cTilde hlow hhigh hcv
  have hcdf := mixed_equilibrium_cdf_valid_and_strict_mono vBar M K cTilde hlow hhigh hcv
  have hMK : 0 < M - K := sub_pos.mpr hhigh
  have hMK_le_K : M - K ≤ K := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p
    unfold mixedEquilibriumGlobalCDF
    split_ifs with h1 h2
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hcdf.2.2.1 p (not_le.mp h1).le (not_le.mp h2).le
  · intro p₁ p₂ hp12
    unfold mixedEquilibriumGlobalCDF
    by_cases h1a : p₁ ≤ mixedLowerPrice vBar M K cTilde
    · rw [if_pos h1a]
      by_cases h1b : p₂ ≤ mixedLowerPrice vBar M K cTilde
      · rw [if_pos h1b]
      · rw [if_neg h1b]
        by_cases h2b : vBar ≤ p₂
        · rw [if_pos h2b]; exact zero_le_one
        · rw [if_neg h2b]
          exact (hcdf.2.2.1 p₂ (not_le.mp h1b).le (not_le.mp h2b).le).1
    · rw [if_neg h1a]
      have h1b : ¬(p₂ ≤ mixedLowerPrice vBar M K cTilde) := by linarith
      rw [if_neg h1b]
      by_cases h2a : vBar ≤ p₁
      · have h2b : vBar ≤ p₂ := le_trans h2a hp12
        rw [if_pos h2a, if_pos h2b]
      · rw [if_neg h2a]
        by_cases h2b : vBar ≤ p₂
        · rw [if_pos h2b]
          exact (hcdf.2.2.1 p₁ (not_le.mp h1a).le (not_le.mp h2a).le).2
        · rw [if_neg h2b]
          rcases eq_or_lt_of_le hp12 with rfl | hlt
          · exact le_rfl
          · exact (hcdf.2.2.2 p₁ p₂ (not_le.mp h1a).le hlt (not_le.mp h2b).le).le
  · intro p p_any hgt
    unfold bertrandEdgeworthProfit bertrandEdgeworthDemand mixedExpectedProfitAgainstCDF
    rw [if_pos hgt, if_pos hgt, mul_zero]
  · intro p_lose hplose
    have hbe : bertrandEdgeworthProfit vBar M K cTilde vBar p_lose = (vBar - cTilde) * (M - K) := by
      unfold bertrandEdgeworthProfit bertrandEdgeworthDemand
      rw [if_neg (lt_irrefl vBar),
        if_neg (by rintro (h1 | h2) <;> linarith),
        if_neg (by linarith), max_eq_right hMK.le, min_eq_right hMK_le_K]
    have hexp : mixedExpectedProfitAgainstCDF vBar M K cTilde vBar = (vBar - cTilde) * (M - K) := by
      unfold mixedExpectedProfitAgainstCDF
      rw [if_neg (lt_irrefl vBar), if_neg (not_lt.mpr hsupp.2.2.1.le), hcdf.2.1]
      ring
    rw [hbe, hexp]
  · intro p p_win p_lose hpv_lt hp_win hpwin_v hplose
    have hpv : p ≤ vBar := hpv_lt.le
    have hprof_win : bertrandEdgeworthProfit vBar M K cTilde p p_win = (p - cTilde) * K := by
      unfold bertrandEdgeworthProfit bertrandEdgeworthDemand
      rw [if_neg (not_lt.mpr hpv), if_pos (Or.inl hp_win), min_eq_left hhigh.le]
    have hprof_lose :
        bertrandEdgeworthProfit vBar M K cTilde p p_lose = (p - cTilde) * (M - K) := by
      unfold bertrandEdgeworthProfit bertrandEdgeworthDemand
      rw [if_neg (not_lt.mpr hpv),
        if_neg (by rintro (h1 | h2) <;> linarith),
        if_neg (by linarith), max_eq_right hMK.le, min_eq_right hMK_le_K]
    rw [hprof_win, hprof_lose]
    unfold mixedEquilibriumGlobalCDF mixedExpectedProfitAgainstCDF
    rw [if_neg (not_lt.mpr hpv)]
    by_cases hlt : p < mixedLowerPrice vBar M K cTilde
    · rw [if_pos hlt.le, if_pos hlt]
      ring
    · have hge : mixedLowerPrice vBar M K cTilde ≤ p := not_lt.mp hlt
      rw [if_neg hlt]
      rcases eq_or_lt_of_le hge with rfl | hgt_low
      · rw [if_pos le_rfl, hcdf.1]
        ring
      · rw [if_neg (not_le.mpr hgt_low), if_neg (not_le.mpr hpv_lt)]
        ring

/-- **Theorem 4.8 (Mixed-Strategy Support Indifference and Off-Support Suboptimality):**
Under `mixedExpectedProfitAgainstCDF`, every price in the
support `[mixedLowerPrice, vBar]` yields identical expected operating profit
`(vBar - cTilde) * (M - K)`, while every off-support price (`p < mixedLowerPrice` or
`p > vBar`) yields strictly lower profit. -/
theorem mixed_equilibrium_indifference_and_no_deviation
    (vBar M K cTilde : ℝ)
    (hlow : M / 2 < K) (hhigh : K < M) (hcv : cTilde < vBar) :
    (∀ p : ℝ, mixedLowerPrice vBar M K cTilde ≤ p → p ≤ vBar →
      mixedExpectedProfitAgainstCDF vBar M K cTilde p =
        mixedEquilibriumProfit vBar M K cTilde) ∧
    (∀ p : ℝ, p < mixedLowerPrice vBar M K cTilde ∨ vBar < p →
      mixedExpectedProfitAgainstCDF vBar M K cTilde p <
        mixedEquilibriumProfit vBar M K cTilde) := by
  have hsupp := mixed_equilibrium_support_and_dispersion vBar M K cTilde hlow hhigh hcv
  have hK : 0 < K := by
    by_contra hle; have hle' : K ≤ 0 := not_lt.mp hle; linarith
  have h2KM : 0 < 2 * K - M := by linarith
  refine ⟨?_, ?_⟩
  · intro p hplow hphigh
    unfold mixedExpectedProfitAgainstCDF mixedEquilibriumProfit
    rw [if_neg (not_lt.mpr hphigh), if_neg (not_lt.mpr hplow)]
    have hpc : 0 < p - cTilde := sub_pos.mpr (lt_of_lt_of_le hsupp.2.1 hplow)
    have hden_pos : 0 < (p - cTilde) * (2 * K - M) := mul_pos hpc h2KM
    unfold mixedEquilibriumCDF
    apply mul_right_cancel₀ hden_pos.ne'
    have h1 :
        (p - cTilde) *
          ((1 - ((p - cTilde) * K - (vBar - cTilde) * (M - K)) /
              ((p - cTilde) * (2 * K - M))) * K +
            (((p - cTilde) * K - (vBar - cTilde) * (M - K)) /
              ((p - cTilde) * (2 * K - M))) * (M - K)) *
          ((p - cTilde) * (2 * K - M)) =
        (p - cTilde) *
          ((((p - cTilde) * (2 * K - M)) -
              ((p - cTilde) * K - (vBar - cTilde) * (M - K))) * K +
            ((p - cTilde) * K - (vBar - cTilde) * (M - K)) * (M - K)) := by
      have hd := hden_pos.ne'
      calc
        (p - cTilde) *
            ((1 - ((p - cTilde) * K - (vBar - cTilde) * (M - K)) /
                ((p - cTilde) * (2 * K - M))) * K +
              (((p - cTilde) * K - (vBar - cTilde) * (M - K)) /
                ((p - cTilde) * (2 * K - M))) * (M - K)) *
            ((p - cTilde) * (2 * K - M))
          = (p - cTilde) *
              ((1 * ((p - cTilde) * (2 * K - M)) -
                  (((p - cTilde) * K - (vBar - cTilde) * (M - K)) /
                    ((p - cTilde) * (2 * K - M))) * ((p - cTilde) * (2 * K - M))) * K +
                ((((p - cTilde) * K - (vBar - cTilde) * (M - K)) /
                  ((p - cTilde) * (2 * K - M))) * ((p - cTilde) * (2 * K - M))) * (M - K)) := by
              ring
        _ = (p - cTilde) *
              ((((p - cTilde) * (2 * K - M)) -
                  ((p - cTilde) * K - (vBar - cTilde) * (M - K))) * K +
                ((p - cTilde) * K - (vBar - cTilde) * (M - K)) * (M - K)) := by
              rw [div_mul_cancel₀ _ hd]
              ring
    rw [h1]
    ring
  · intro p hoff
    rcases hoff with hlt | hgt
    · have hp_le_v : p ≤ vBar := le_trans hlt.le hsupp.2.2.1.le
      unfold mixedExpectedProfitAgainstCDF
      rw [if_neg (not_lt.mpr hp_le_v), if_pos hlt]
      have hlow_eq : (mixedLowerPrice vBar M K cTilde - cTilde) * K =
          mixedEquilibriumProfit vBar M K cTilde := by
        unfold mixedLowerPrice mixedEquilibriumProfit
        field_simp [hK.ne']
        ring
      rw [← hlow_eq]
      exact mul_lt_mul_of_pos_right (by linarith) hK
    · unfold mixedExpectedProfitAgainstCDF
      rw [if_pos hgt]
      exact hsupp.1

/-- **Theorem 4.9 (Comparative Statics of Correlated Upstream Wholesale Price Surges):**
A correlated wholesale cost surge (`c₁ < c₂ < vBar`) within the active intermediate-capacity
Bertrand-Edgeworth regime (`M / 2 < K < M`) strictly raises the minimum price floor
`mixedLowerPrice`, keeps post-surge dispersion and profit strictly positive, and strictly
compresses both `mixedPriceDispersion` and `mixedEquilibriumProfit`. -/
theorem correlated_wholesale_shock_compresses_dispersion
    (vBar M K c₁ c₂ : ℝ)
    (hlow : M / 2 < K) (hhigh : K < M) (hc : c₁ < c₂) (hc₂ : c₂ < vBar) :
    mixedLowerPrice vBar M K c₁ < mixedLowerPrice vBar M K c₂ ∧
      0 < mixedPriceDispersion vBar M K c₂ ∧
      mixedPriceDispersion vBar M K c₂ < mixedPriceDispersion vBar M K c₁ ∧
      0 < mixedEquilibriumProfit vBar M K c₂ ∧
      mixedEquilibriumProfit vBar M K c₂ < mixedEquilibriumProfit vBar M K c₁ := by
  have hsupp₂ := mixed_equilibrium_support_and_dispersion vBar M K c₂ hlow hhigh hc₂
  have hK : 0 < K := by
    by_contra hle; have hle' : K ≤ 0 := not_lt.mp hle; linarith
  have hMK : 0 < M - K := sub_pos.mpr hhigh
  have h2KM : 0 < 2 * K - M := by linarith
  have hΔc : 0 < c₂ - c₁ := sub_pos.mpr hc
  refine ⟨?_, hsupp₂.2.2.2.2, ?_, hsupp₂.1, ?_⟩
  · unfold mixedLowerPrice
    have hdiff :
        (c₂ + (vBar - c₂) * ((M - K) / K)) - (c₁ + (vBar - c₁) * ((M - K) / K)) =
          (c₂ - c₁) * ((2 * K - M) / K) := by
      field_simp [hK.ne']
      ring
    have hpos : 0 < (c₂ - c₁) * ((2 * K - M) / K) := mul_pos hΔc (div_pos h2KM hK)
    linarith
  · unfold mixedPriceDispersion mixedLowerPrice
    have hdiff :
        (vBar - (c₁ + (vBar - c₁) * ((M - K) / K))) -
          (vBar - (c₂ + (vBar - c₂) * ((M - K) / K))) =
          (c₂ - c₁) * ((2 * K - M) / K) := by
      field_simp [hK.ne']
      ring
    have hpos : 0 < (c₂ - c₁) * ((2 * K - M) / K) := mul_pos hΔc (div_pos h2KM hK)
    linarith
  · unfold mixedEquilibriumProfit
    have hpos : 0 < (c₂ - c₁) * (M - K) := mul_pos hΔc hMK
    linarith

/-- **Theorem 4.10 (Correlated Multi-Homing Joint Outage Monotonicity and Risk Reduction):**
For marginal outage rate `π ∈ (0, 1)`, joint dual-homing outage probability equals `π^2`
under independent infrastructure (`ρ = 0`), degenerates to `π` under common-mode full
correlation (`ρ = 1`), strictly increases in `ρ`, and lies strictly below marginal risk `π`
if and only if `ρ < 1`. -/
theorem correlated_joint_outage_bounds_and_monotonicity
    (π ρ₁ ρ₂ : ℝ)
    (hπ0 : 0 < π) (hπ1 : π < 1) (hρ : ρ₁ < ρ₂) :
    correlatedJointOutageProb π 0 = π ^ 2 ∧
      correlatedJointOutageProb π 1 = π ∧
      correlatedJointOutageProb π ρ₁ < correlatedJointOutageProb π ρ₂ ∧
      (correlatedJointOutageProb π ρ₁ < π ↔ ρ₁ < 1) := by
  unfold correlatedJointOutageProb
  have hπ1m : 0 < π * (1 - π) := mul_pos hπ0 (sub_pos.mpr hπ1)
  have hpos : 0 < (ρ₂ - ρ₁) * π * (1 - π) :=
    mul_pos (mul_pos (sub_pos.mpr hρ) hπ0) (sub_pos.mpr hπ1)
  refine ⟨by ring, by ring, by nlinarith, ?_⟩
  have hdiff : π - (π ^ 2 + ρ₁ * π * (1 - π)) = (1 - ρ₁) * (π * (1 - π)) := by ring
  constructor
  · intro hlt
    have hmul : 0 < (1 - ρ₁) * (π * (1 - π)) := by linarith
    have h1m : 0 < 1 - ρ₁ := pos_of_mul_pos_left hmul hπ1m.le
    linarith
  · intro hlt1
    have hmul : 0 < (1 - ρ₁) * (π * (1 - π)) := mul_pos (sub_pos.mpr hlt1) hπ1m
    linarith

/-- **Theorem 4.11 (Critical Correlation Threshold Destroying Multi-Homing Advantage):**
For `0 < π < 1` and `0 < S`, correlated dual-homing failover becomes strictly costlier than
refund-only SLA exposure (`w + δ + π * S < correlatedFailoverUnitCost`) if and only if
inter-supplier outage correlation exceeds `1 - (r₂ / π + φ + w₂) / ((1 - π) * S)`. -/
theorem correlated_outage_destroys_failover_iff
    (w δ r₂ π φ w₂ ρ S : ℝ)
    (hπ0 : 0 < π) (hπ1 : π < 1) (hS : 0 < S) :
    w + δ + π * S < correlatedFailoverUnitCost w δ r₂ π φ w₂ ρ S ↔
      1 - (r₂ / π + φ + w₂) / ((1 - π) * S) < ρ := by
  unfold correlatedFailoverUnitCost correlatedJointOutageProb
  have h1mπS : 0 < (1 - π) * S := mul_pos (sub_pos.mpr hπ1) hS
  have hπ1mπS : 0 < π * ((1 - π) * S) := mul_pos hπ0 h1mπS
  constructor
  · intro hlt
    have hmul : (1 - ρ) * (π * ((1 - π) * S)) < r₂ + π * (φ + w₂) := by nlinarith
    have hdiv1 : 1 - ρ < (r₂ + π * (φ + w₂)) / (π * ((1 - π) * S)) :=
      (lt_div_iff₀ hπ1mπS).mpr hmul
    have hsimp :
        (r₂ + π * (φ + w₂)) / (π * ((1 - π) * S)) =
          (r₂ / π + φ + w₂) / ((1 - π) * S) := by
      field_simp [hπ0.ne', (sub_pos.mpr hπ1).ne', hS.ne']
      ring
    rw [hsimp] at hdiv1
    linarith
  · intro hρ
    have hdiv1 : 1 - ρ < (r₂ / π + φ + w₂) / ((1 - π) * S) := by linarith
    have hsimp :
        (r₂ / π + φ + w₂) / ((1 - π) * S) =
          (r₂ + π * (φ + w₂)) / (π * ((1 - π) * S)) := by
      field_simp [hπ0.ne', (sub_pos.mpr hπ1).ne', hS.ne']
      ring
    rw [hsimp, lt_div_iff₀ hπ1mπS] at hdiv1
    nlinarith

/-- **Theorem 4.12 (Intermediate-Regime Competitive Correlation Solvency Threshold):**
In the zero-switching-cost intermediate-capacity Bertrand-Edgeworth regime (`M / 2 < K < M`)
with positive fixed overhead `F > 0`, dual-homing brokers operate in an active market
(`correlatedFailoverUnitCost < vBar`) and cover fixed overhead in mixed equilibrium
(`F ≤ mixedEquilibriumProfit`) if and only if inter-supplier outage correlation `ρ` lies at
or below the competitive solvency threshold. -/
theorem competitive_correlation_solvency_threshold_iff
    (vBar M K F w δ r₂ π φ w₂ ρ S : ℝ)
    (hlow : M / 2 < K) (hhigh : K < M) (hF : 0 < F)
    (hπ0 : 0 < π) (hπ1 : π < 1) (hS : 0 < S) :
    0 < 2 * K - M ∧
    ((correlatedFailoverUnitCost w δ r₂ π φ w₂ ρ S < vBar ∧
      F ≤ mixedEquilibriumProfit vBar M K (correlatedFailoverUnitCost w δ r₂ π φ w₂ ρ S)) ↔
      ρ ≤ (vBar - F / (M - K) - w - δ - r₂ - π * (φ + w₂) - π ^ 2 * S) /
        (π * (1 - π) * S)) := by
  have hMK : 0 < M - K := sub_pos.mpr hhigh
  have h2KM : 0 < 2 * K - M := by linarith
  have hden : 0 < π * (1 - π) * S :=
    mul_pos (mul_pos hπ0 (sub_pos.mpr hπ1)) hS
  refine ⟨h2KM, ?_⟩
  unfold mixedEquilibriumProfit correlatedFailoverUnitCost correlatedJointOutageProb
  rw [le_div_iff₀ hden]
  constructor
  · rintro ⟨_, hsolv⟩
    have hdiv : F / (M - K) ≤
        vBar - (w + δ + r₂ + π * (φ + w₂) + (π ^ 2 + ρ * π * (1 - π)) * S) :=
      (div_le_iff₀ hMK).mpr hsolv
    nlinarith
  · intro hρ
    have hdiv : F / (M - K) ≤
        vBar - (w + δ + r₂ + π * (φ + w₂) + (π ^ 2 + ρ * π * (1 - π)) * S) := by
      nlinarith
    have hFdiv_pos : 0 < F / (M - K) := div_pos hF hMK
    exact ⟨by linarith, (div_le_iff₀ hMK).mp hdiv⟩

/-- **Theorem 4.13 (Broker Default Spillover and Secondary Contagion Threshold):**
When primary Broker 1 defaults under a common shock (`R₁ < L₁`) and fraction `ψ` of its
obligated SLA workload `q₁ > 0` spills over onto standalone-solvent Broker 2 (`L₂ ≤ R₂`)
at emergency spot deficit `Δw_emerg > 0`, Broker 2 suffers secondary contagion insolvency
if and only if spillover intensity `ψ` exceeds `(R₂ - L₂) / (q₁ * Δw_emerg)`. -/
theorem broker_default_spillover_contagion_iff
    (R₁ L₁ R₂ L₂ q₁ Δw_emerg ψ : ℝ)
    (hdef1 : R₁ < L₁) (hsolv2 : L₂ ≤ R₂)
    (hq₁ : 0 < q₁) (hΔw : 0 < Δw_emerg) :
    (L₁ - R₁ > 0 ∧ 0 ≤ R₂ - L₂) ∧
      (R₂ < L₂ + ψ * q₁ * Δw_emerg ↔ (R₂ - L₂) / (q₁ * Δw_emerg) < ψ) := by
  have hden : 0 < q₁ * Δw_emerg := mul_pos hq₁ hΔw
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [div_lt_iff₀ hden]
  constructor <;> intro h <;> nlinarith

end ComputeBrokerageSla
