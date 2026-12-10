import JustRHLean.SamplingPsi
import JustRHLean.LinearGrowth
import JustRHLean.WindowHelpers
import JustRHLean.ExponentialTails
import JustRHLean.GammaTails

/-!
# JustRH, Section 2: the window criterion from the pole expansion

`thm:window-criterion` compares two expressions for the Taylor coefficients
`T_{n-1} = ∫_0^∞ G(e^u) e^{-σu} u^{n-1}/(n-1)! du` of the Mellin transform of `G` at a real point
`σ > 1`.

* `cosine_blocks` is `thm:cosine-blocks`.
* `windowCoeff_le` is the upper bound `eq:coefficient-upper-bound` for the coefficients from a
  window.
* `PoleCoefficientInput` is the expansion `eq:coefficient-poles` of the coefficients from the
  nearest conjugate pair of poles, at a base point `σ` with `log (r / (σ - 1))` small.
* `window_criterion_of_poleInput` proves `thm:window-criterion` from `PoleCoefficientInput`.
-/

noncomputable section

namespace JustRH

open Set Real Filter MeasureTheory Topology

/-- `thm:cosine-blocks`: every block of `⌈2π/φ⌉` consecutive integers contains `j` with
`cos (α + j φ) ≥ 1/2`. -/
lemma cosine_blocks {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < π / 2) (α : ℝ) (m : ℕ) :
    ∃ j : ℕ, m ≤ j ∧ j < m + ⌈2 * π / φ⌉₊ ∧ 1 / 2 ≤ cos (α + j * φ) := by
  have hπ := Real.pi_pos
  set β : ℝ := α + m * φ with hβ
  set t : ℤ := ⌈(β - π / 3) / (2 * π)⌉ with ht
  have ht1 : (β - π / 3) / (2 * π) ≤ t := Int.le_ceil _
  have ht2 : (t : ℝ) < (β - π / 3) / (2 * π) + 1 := Int.ceil_lt_add_one _
  have ht1' : β - π / 3 ≤ t * (2 * π) := by
    rwa [div_le_iff₀ (by positivity)] at ht1
  have ht2' : t * (2 * π) < β - π / 3 + 2 * π := by
    have := mul_lt_mul_of_pos_right ht2 (show (0 : ℝ) < 2 * π by positivity)
    have h2 : ((β - π / 3) / (2 * π) + 1) * (2 * π) = β - π / 3 + 2 * π := by
      field_simp
    linarith
  set g : ℝ := max 0 (t * (2 * π) - π / 3 - β) with hg
  have hg0 : 0 ≤ g := le_max_left _ _
  have hg1 : g < 4 * π / 3 := by
    rw [hg, max_lt_iff]; constructor <;> linarith
  set j' : ℕ := ⌈g / φ⌉₊ with hj'
  have hj1 : g / φ ≤ j' := Nat.le_ceil _
  have hj2 : (j' : ℝ) < g / φ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hj1' : g ≤ j' * φ := by rwa [div_le_iff₀ hφ0] at hj1
  have hj2' : j' * φ < g + φ := by
    have := mul_lt_mul_of_pos_right hj2 hφ0
    have h2 : (g / φ + 1) * φ = g + φ := by field_simp
    linarith
  have hjN : j' < ⌈2 * π / φ⌉₊ := by
    have h1 : (j' : ℝ) < 2 * π / φ := by
      have h2 : g / φ + 1 ≤ 2 * π / φ := by
        rw [div_add_one hφ0.ne', div_le_div_iff_of_pos_right hφ0]
        linarith
      linarith
    have h3 : 2 * π / φ ≤ ⌈2 * π / φ⌉₊ := Nat.le_ceil _
    exact_mod_cast h1.trans_le h3
  refine ⟨m + j', Nat.le_add_right _ _, by omega, ?_⟩
  set y : ℝ := β + j' * φ - t * (2 * π) with hy
  have hylo : -(π / 3) ≤ y := by
    have : t * (2 * π) - π / 3 - β ≤ g := le_max_right _ _
    rw [hy]; linarith
  have hyhi : y ≤ π / 3 := by
    rcases le_or_gt (t * (2 * π) - π / 3 - β) 0 with h | h
    · have hg' : g = 0 := max_eq_left h
      have hj0 : j' = 0 := by rw [hj', hg']; simp
      rw [hy, hj0]; push_cast; linarith
    · have hg' : g = t * (2 * π) - π / 3 - β := max_eq_right h.le
      rw [hy]; linarith
  have hcos : cos (α + ((m + j' : ℕ) : ℝ) * φ) = cos y := by
    have h1 : α + ((m + j' : ℕ) : ℝ) * φ = y + t * (2 * π) := by
      rw [hy, hβ]; push_cast; ring
    rw [h1, Real.cos_add_int_mul_two_pi]
  rw [hcos, ← Real.cos_abs y, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg y) (by linarith)
    (abs_le.2 ⟨hylo, hyhi⟩)

lemma measurable_G : Measurable G := by
  have h2 : Measurable (fun p : ℕ × ℝ =>
      ∑ n ∈ Finset.Icc 1 p.1, ArithmeticFunction.vonMangoldt n * (p.2 / (n : ℝ) - 1)) :=
    measurable_from_prod_countable_right fun N =>
      Finset.measurable_sum (Finset.Icc 1 N) fun n _ => by fun_prop
  have h1 : Measurable (fun x : ℝ =>
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x / (n : ℝ) - 1)) :=
    h2.comp (Nat.measurable_floor.prodMk measurable_id)
  exact (h1.sub (measurable_id.mul Real.measurable_log)).add (measurable_const.mul measurable_id)

lemma measurable_density (k : ℕ) (a : ℝ) : Measurable (density k a) := by
  unfold density; fun_prop

lemma integrableOn_density (k : ℕ) {b : ℝ} (hb : 0 < b) : IntegrableOn (density k b) (Ioi 0) :=
  gamma_density_integrableOn k hb

lemma integral_density (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ u in Ioi 0, density k b u = b ^ (-(k + 1 : ℝ)) :=
  gamma_density_integrand k hb

/-- `density k σ u * e^u = density k (σ - 1) u`. -/
lemma density_mul_exp_self (k : ℕ) (σ u : ℝ) :
    density k σ u * exp u = density k (σ - 1) u := by
  rw [density_mul_exp k (σ - 1) σ u, show (σ - (σ - 1)) * u = u by ring]; ring

/-- The Taylor coefficient `T_k` of the Mellin transform of `G` at `σ`, as in
`eq:coefficient-integral`, with `k = n - 1`. -/
def windowCoeff (σ : ℝ) (k : ℕ) : ℝ := ∫ u in Ioi 0, G (exp u) * density k σ u

lemma abs_G_exp_mul_density_le {σ u : ℝ} (k : ℕ) (hu : 0 ≤ u) :
    |G (exp u)| * density k σ u ≤ growthB * density k (σ - 1) u := by
  have h1 : |G (exp u)| ≤ growthB * exp u := abs_G_le (Real.one_le_exp hu)
  calc |G (exp u)| * density k σ u ≤ growthB * exp u * density k σ u :=
        mul_le_mul_of_nonneg_right h1 (density_nonneg hu)
    _ = growthB * density k (σ - 1) u := by rw [← density_mul_exp_self]; ring

lemma integrableOn_windowCoeff {σ : ℝ} (hσ : 1 < σ) (k : ℕ) :
    IntegrableOn (fun u => G (exp u) * density k σ u) (Ioi 0) := by
  refine Integrable.mono' ((integrableOn_density k (sub_pos.2 hσ)).const_mul growthB)
    ((measurable_G.comp Real.measurable_exp).mul (measurable_density k σ)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
  have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (density_nonneg hu0)]
  exact abs_G_exp_mul_density_le k hu0

/-- `eq:coefficient-upper-bound`: the coefficients from a window. Here `L = log Y`. -/
theorem windowCoeff_le {C θ σ lam L d : ℝ} {n : ℕ} (hn : 0 < n) (hC : 0 ≤ C)
    (hσ : 1 < σ) (hθ : θ < σ) (hL : 0 < L) (hlam : 1 < lam)
    (hz1 : (σ - 1) * L / n ≤ 1) (hz2 : 1 ≤ (σ - 1) * (lam * L) / n)
    (hd1 : d ≤ windowI ((σ - 1) * L / n)) (hd2 : d ≤ windowI ((σ - 1) * (lam * L) / n))
    (hwin : ∀ u ∈ Icc L (lam * L), G (exp u) ≤ C * exp (θ * u)) :
    windowCoeff σ (n - 1) ≤
      2 * growthB * ((σ - 1) ^ (-(n : ℝ)) * exp (-(n : ℝ) * d)) + C * (σ - θ) ^ (-(n : ℝ)) := by
  set k : ℕ := n - 1 with hk
  have hkn : ((k : ℝ) + 1) = n := by
    have : k + 1 = n := Nat.sub_add_cancel hn
    exact_mod_cast this
  set a : ℝ := σ - 1 with ha_def
  have ha : 0 < a := sub_pos.2 hσ
  have hb : 0 < σ - θ := sub_pos.2 hθ
  have hB := growthB_pos
  have hlamL : L < lam * L := by nlinarith
  have hda := integrableOn_density k ha
  have hdθ := integrableOn_density k hb
  set bound : ℝ → ℝ := fun u => growthB * (Ioc 0 L).indicator (density k a) u +
    growthB * (Ioi (lam * L)).indicator (density k a) u + C * density k (σ - θ) u with hbound
  have hint_bound : IntegrableOn bound (Ioi 0) :=
    (((hda.indicator measurableSet_Ioc).const_mul growthB).add
      ((hda.indicator measurableSet_Ioi).const_mul growthB)).add (hdθ.const_mul C)
  have hle : ∀ u ∈ Ioi (0 : ℝ), G (exp u) * density k σ u ≤ bound u := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hu
    have hdσ : 0 ≤ density k σ u := density_nonneg hu0.le
    have hdθ0 : 0 ≤ density k (σ - θ) u := density_nonneg hu0.le
    have hda0 : 0 ≤ density k a u := density_nonneg hu0.le
    have hGa : G (exp u) * density k σ u ≤ growthB * density k a u :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hdσ).trans (abs_G_exp_mul_density_le k hu0.le)
    by_cases h1 : u ≤ L
    · have hi1 : (Ioc 0 L).indicator (density k a) u = density k a u :=
        indicator_of_mem (show u ∈ Ioc 0 L from ⟨hu0, h1⟩) _
      have hi2 : (Ioi (lam * L)).indicator (density k a) u = 0 :=
        indicator_of_notMem (by simp only [mem_Ioi, not_lt]; linarith) _
      simp only [hbound, hi1, hi2]
      nlinarith
    · by_cases h2 : lam * L < u
      · have hi1 : (Ioc 0 L).indicator (density k a) u = 0 :=
          indicator_of_notMem (by simp only [mem_Ioc, not_and, not_le]; intro _; linarith) _
        have hi2 : (Ioi (lam * L)).indicator (density k a) u = density k a u :=
          indicator_of_mem (show u ∈ Ioi (lam * L) from h2) _
        simp only [hbound, hi1, hi2]
        nlinarith
      · have hi1 : (Ioc 0 L).indicator (density k a) u = 0 :=
          indicator_of_notMem (by simp only [mem_Ioc, not_and, not_le]; intro _; linarith) _
        have hi2 : (Ioi (lam * L)).indicator (density k a) u = 0 :=
          indicator_of_notMem (by simpa using not_lt.1 h2) _
        have hG : G (exp u) ≤ C * exp (θ * u) := hwin u ⟨(not_le.1 h1).le, not_lt.1 h2⟩
        have hdd : density k (σ - θ) u = exp (θ * u) * density k σ u := by
          rw [density_mul_exp k (σ - θ) σ u, show (σ - (σ - θ)) * u = θ * u by ring]
        simp only [hbound, hi1, hi2, hdd]
        have := mul_le_mul_of_nonneg_right hG hdσ
        nlinarith
  have hmono : windowCoeff σ k ≤ ∫ u in Ioi 0, bound u :=
    setIntegral_mono_on (integrableOn_windowCoeff hσ k) hint_bound measurableSet_Ioi hle
  have hI1 : ∫ u in Ioi 0, (Ioc 0 L).indicator (density k a) u = ∫ u in Ioc 0 L, density k a u := by
    rw [setIntegral_indicator measurableSet_Ioc]
    congr 2
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; tauto
  have hI2 : ∫ u in Ioi 0, (Ioi (lam * L)).indicator (density k a) u =
      ∫ u in Ioi (lam * L), density k a u := by
    rw [setIntegral_indicator measurableSet_Ioi]
    congr 2
    ext x; simp only [mem_inter_iff, mem_Ioi]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by nlinarith, h⟩
  have hsplit : ∫ u in Ioi 0, bound u = growthB * (∫ u in Ioc 0 L, density k a u) +
      growthB * (∫ u in Ioi (lam * L), density k a u) + C * (σ - θ) ^ (-(n : ℝ)) := by
    have e1 := (hda.indicator (measurableSet_Ioc (a := (0 : ℝ)) (b := L))).const_mul growthB
    have e2 := (hda.indicator (measurableSet_Ioi (a := lam * L))).const_mul growthB
    have e3 := hdθ.const_mul C
    have h12 := integral_add e1 e2
    have h123 := integral_add (e1.add e2) e3
    simp only [Pi.add_apply] at h123
    simp only [hbound]
    rw [h123, h12, integral_const_mul, integral_const_mul, integral_const_mul, hI1, hI2,
      integral_density k hb, hkn]
  have ht1 := exponential_tail_left n hn ha hL hz1
  have ht2 := exponential_tail_right n hn ha (by positivity : 0 < lam * L) hz2
  have han : 0 ≤ a ^ (-(n : ℝ)) := Real.rpow_nonneg ha.le _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have he1 : exp (-(n : ℝ) * windowI (a * L / n)) ≤ exp (-(n : ℝ) * d) :=
    Real.exp_le_exp.2 (by nlinarith)
  have he2 : exp (-(n : ℝ) * windowI (a * (lam * L) / n)) ≤ exp (-(n : ℝ) * d) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hT1 : ∫ u in Ioc 0 L, density k a u ≤ a ^ (-(n : ℝ)) * exp (-(n : ℝ) * d) :=
    ht1.trans (mul_le_mul_of_nonneg_left he1 han)
  have hT2 : ∫ u in Ioi (lam * L), density k a u ≤ a ^ (-(n : ℝ)) * exp (-(n : ℝ) * d) :=
    ht2.trans (mul_le_mul_of_nonneg_left he2 han)
  rw [hsplit] at hmono
  have h1 := mul_le_mul_of_nonneg_left hT1 hB.le
  have h2 := mul_le_mul_of_nonneg_left hT2 hB.le
  linarith

/-- The expansion `eq:coefficient-poles` at a base point. For a zero `ρ₀` of `ζ` with
`Re ρ₀ > θ` and every `δ > 0`, there is a real `σ > 1` and a conjugate pair of poles of the Mellin
transform of `G` at distance `r` from `σ`, with `σ - 1 < r < σ - θ` and `log (r / (σ - 1)) < δ`,
such that `r^n T_{n-1} - 2 R cos (α + n φ)` tends to `0`. Here `R > 0` is the absolute value of
the residue, `α` is its argument, and `σ - ρ = r e^{-iφ}` with `0 < φ < π/2`. -/
def PoleCoefficientInput : Prop :=
  ∀ (theta : ℝ) (ρ₀ : ℂ), 0 ≤ theta → theta < 1 → riemannZeta ρ₀ = 0 → theta < ρ₀.re → ρ₀ ≠ 1 →
    ∀ δ : ℝ, 0 < δ → ∃ σ r R φ α : ℝ, 1 < σ ∧ σ - 1 < r ∧ r < σ - theta ∧
      Real.log (r / (σ - 1)) < δ ∧ 0 < R ∧ 0 < φ ∧ φ < π / 2 ∧
      Tendsto (fun k : ℕ => r ^ (k + 1) * windowCoeff σ k -
        2 * R * cos (α + ((k + 1 : ℕ) : ℝ) * φ)) atTop (𝓝 0)

set_option maxHeartbeats 800000 in
-- one long proof with many real-arithmetic steps
/-- `thm:window-criterion` from the pole expansion `PoleCoefficientInput`. -/
theorem window_criterion_of_poleInput (hP : PoleCoefficientInput) : WindowCriterionStatement := by
  intro theta lam C htheta0 htheta1 hlam hC h s hsre hs1 hzero
  obtain ⟨c₁, c₂, d, hc₁, hc₁₂, hc₂, hr₁, hr₂, hd, hdpos⟩ := exists_window_base_point hlam
  obtain ⟨σ, r, R, φ, α, hσ, har, hrθ, hlog, hR, hφ0, hφ1, hT⟩ :=
    hP theta s htheta0 htheta1 hzero hsre hs1 (d / 2) (by positivity)
  set a : ℝ := σ - 1 with ha_def
  have ha : 0 < a := sub_pos.2 hσ
  have hr : 0 < r := ha.trans har
  have hb : 0 < σ - theta := hr.trans hrθ
  have hc₁0 : 0 < c₁ := by linarith
  have hc₂0 : 0 < c₂ := by linarith
  have hB := growthB_pos
  set q : ℝ := r / (σ - theta) with hq_def
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hb).2 hrθ
  set N : ℕ := ⌈2 * π / φ⌉₊ with hN_def
  -- the two eventual bounds
  have h1 : ∀ᶠ k : ℕ in atTop,
      |r ^ (k + 1) * windowCoeff σ k - 2 * R * cos (α + ((k + 1 : ℕ) : ℝ) * φ)| < R / 2 := by
    have := Metric.tendsto_nhds.1 hT (R / 2) (by positivity)
    simpa [Real.dist_eq] using this
  have he0 : 0 ≤ exp (-(d / 2)) := (exp_pos _).le
  have he1 : exp (-(d / 2)) < 1 := by
    have := Real.exp_lt_exp.2 (show -(d / 2) < 0 by linarith)
    simpa using this
  have h2 : Tendsto (fun n : ℕ => 2 * growthB * exp (-(d / 2)) ^ n + C * q ^ n) atTop (𝓝 0) := by
    have t1 := (tendsto_pow_atTop_nhds_zero_of_lt_one he0 he1).const_mul (2 * growthB)
    have t2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C
    simpa using t1.add t2
  have h3 : ∀ᶠ n : ℕ in atTop, 2 * growthB * exp (-(d / 2)) ^ n + C * q ^ n < R / 2 :=
    (tendsto_order.1 h2).2 _ (by positivity)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (h1.and h3)
  -- a window far enough out
  set L₀ : ℝ := max ((n₁ + 1) / (c₁ * a)) ((N + 1) / ((c₂ - c₁) * a)) with hL₀
  have hL₀pos : 0 < L₀ := lt_max_of_lt_left (by positivity)
  obtain ⟨Y, hY, hwin⟩ := h (exp L₀)
  have hYpos : 0 < Y := (exp_pos _).trans_le hY
  set L : ℝ := Real.log Y with hL_def
  have hLL₀ : L₀ ≤ L := (Real.le_log_iff_exp_le hYpos).2 hY
  have hL : 0 < L := hL₀pos.trans_le hLL₀
  have hYexp : exp L = Y := Real.exp_log hYpos
  have hL1 : (n₁ : ℝ) + 1 ≤ c₁ * a * L := by
    have : (n₁ + 1) / (c₁ * a) ≤ L := (le_max_left _ _).trans hLL₀
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hL2 : (N : ℝ) + 1 ≤ (c₂ - c₁) * a * L := by
    have : (N + 1) / ((c₂ - c₁) * a) ≤ L := (le_max_right _ _).trans hLL₀
    rwa [div_le_iff₀ (mul_pos (by linarith) ha), mul_comm] at this
  -- a good index in the window
  set m : ℕ := ⌈c₁ * a * L⌉₊ with hm_def
  have hm1 : c₁ * a * L ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < c₁ * a * L + 1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨j, hmj, hjN, hcos⟩ := cosine_blocks hφ0 hφ1 α m
  have hmj' : (m : ℝ) ≤ j := by exact_mod_cast hmj
  have hjN' : (j : ℝ) + 1 ≤ m + N := by exact_mod_cast hjN
  have hj1 : c₁ * a * L ≤ j := hm1.trans hmj'
  have hj2 : (j : ℝ) ≤ c₂ * a * L := by nlinarith
  have hjn₁ : n₁ + 1 ≤ j := by
    have : ((n₁ + 1 : ℕ) : ℝ) ≤ j := by push_cast; linarith
    exact_mod_cast this
  have hj0 : 0 < j := by omega
  have hj0' : (0 : ℝ) < j := by exact_mod_cast hj0
  have haL : 0 < a * L := mul_pos ha hL
  -- lower bound from the poles
  have hlow : R / 2 < r ^ j * windowCoeff σ (j - 1) := by
    have h := (hn₁ (j - 1) (by omega)).1
    rw [Nat.sub_add_cancel hj0] at h
    have h' := (abs_lt.1 h).1
    have h'' : R ≤ 2 * R * cos (α + (j : ℝ) * φ) := by nlinarith
    linarith
  -- upper bound from the window
  have hz1 : a * L / j ≤ 1 := by
    rw [div_le_one hj0']; nlinarith
  have hz2 : 1 ≤ a * (lam * L) / j := by
    rw [one_le_div hj0']; nlinarith
  have hd1 : d ≤ windowI (a * L / j) := by
    have hle : a * L / j ≤ 1 / c₁ := by
      rw [div_le_div_iff₀ hj0' hc₁0]; nlinarith
    have hpos : 0 < a * L / j := by positivity
    have h1c : (1 / c₁) ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, hr₁⟩
    have h2c : a * L / j ∈ Ioo (0 : ℝ) 1 := ⟨hpos, hle.trans_lt hr₁⟩
    have := windowI_strictAntiOn.antitoneOn h2c h1c hle
    rw [hd]; exact (min_le_left _ _).trans this
  have hd2 : d ≤ windowI (a * (lam * L) / j) := by
    have hle : lam / c₂ ≤ a * (lam * L) / j := by
      rw [div_le_div_iff₀ hc₂0 hj0']; nlinarith
    have := windowI_strictMonoOn.monotoneOn (show lam / c₂ ∈ Ioi (1 : ℝ) from hr₂)
      (show a * (lam * L) / j ∈ Ioi (1 : ℝ) from hr₂.trans_le hle) hle
    rw [hd]; exact (min_le_right _ _).trans this
  have hwin' : ∀ u ∈ Icc L (lam * L), G (exp u) ≤ C * exp (theta * u) := by
    intro u hu
    have hx : exp u ∈ Icc Y (Y ^ lam) := by
      constructor
      · rw [← hYexp]; exact Real.exp_le_exp.2 hu.1
      · rw [← hYexp, ← Real.exp_mul, mul_comm]; exact Real.exp_le_exp.2 hu.2
    have := hwin (exp u) hx
    rwa [← Real.exp_mul, mul_comm u theta] at this
  have hup := windowCoeff_le (n := j) hj0 hC.le hσ (by linarith) hL hlam hz1 hz2 hd1 hd2 hwin'
  -- comparison
  have hrj : 0 < r ^ j := pow_pos hr j
  have hup' := mul_le_mul_of_nonneg_left hup hrj.le
  have hA : r ^ j * (a ^ (-(j : ℝ)) * exp (-(j : ℝ) * d)) ≤ exp (-(d / 2)) ^ j := by
    have e1 : a ^ (-(j : ℝ)) = (a ^ j)⁻¹ := by
      rw [Real.rpow_neg ha.le, Real.rpow_natCast]
    have e2 : exp (-(j : ℝ) * d) = exp (-d) ^ j := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have e3 : r / a ≤ exp (d / 2) := by
      rw [← Real.exp_log (div_pos hr ha)]; exact Real.exp_le_exp.2 hlog.le
    have e4 : r ^ j * ((a ^ j)⁻¹ * exp (-d) ^ j) = (r / a * exp (-d)) ^ j := by
      rw [mul_pow, div_pow]; ring
    rw [e1, e2, e4]
    refine pow_le_pow_left₀ (by positivity) ?_ j
    calc r / a * exp (-d) ≤ exp (d / 2) * exp (-d) :=
          mul_le_mul_of_nonneg_right e3 (exp_pos _).le
      _ = exp (-(d / 2)) := by rw [← Real.exp_add]; congr 1; ring
  have hQ : r ^ j * (σ - theta) ^ (-(j : ℝ)) = q ^ j := by
    rw [Real.rpow_neg hb.le, Real.rpow_natCast, hq_def, div_pow]; ring
  have hfin := (hn₁ j (by omega)).2
  have hA' := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * growthB)
  have hQ' : r ^ j * (C * (σ - theta) ^ (-(j : ℝ))) = C * q ^ j := by rw [← hQ]; ring
  have hexp : r ^ j * (2 * growthB * (a ^ (-(j : ℝ)) * exp (-(j : ℝ) * d)) +
      C * (σ - theta) ^ (-(j : ℝ))) =
      2 * growthB * (r ^ j * (a ^ (-(j : ℝ)) * exp (-(j : ℝ) * d))) +
      r ^ j * (C * (σ - theta) ^ (-(j : ℝ))) := by ring
  rw [hexp, hQ'] at hup'
  linarith

end JustRH
