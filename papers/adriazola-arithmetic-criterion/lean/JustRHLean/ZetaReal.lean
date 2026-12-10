import Mathlib

/-!
# JustRH, Section 2: `ζ` has no zero on the real segment `(0, 1)`

The manuscript uses the alternating representation
`(1 - 2^{1-t}) ζ(t) = ∑_{j ≥ 1} ((2j-1)^{-t} - (2j)^{-t}) > 0` for `0 < t < 1`.
`etaSum` is the series on the right. It is analytic on `Re s > 0`, it equals
`(1 - 2 · 2^{-s}) ζ(s)` on `Re s > 1`, and the identity theorem extends this to `Re s > 0`.
-/

noncomputable section

namespace JustRH

open Set Filter Topology

/-- The `j`th term `(2j+1)^{-s} - (2j+2)^{-s}` of the alternating series. -/
def etaTerm (s : ℂ) (j : ℕ) : ℂ :=
  (((2 * j : ℕ) : ℂ) + 1) ^ (-s) - (((2 * j + 1 : ℕ) : ℂ) + 1) ^ (-s)

/-- The alternating series `∑_j ((2j+1)^{-s} - (2j+2)^{-s})`. -/
def etaSum (s : ℂ) : ℂ := ∑' j : ℕ, etaTerm s j

lemma etaSum_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    etaSum s = (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s := by
  set f : ℕ → ℂ := fun n => ((n : ℂ) + 1) ^ (-s) with hf_def
  have hf : Summable f := by
    have h1 := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
    refine h1.congr fun n => ?_
    simp only [hf_def]
    rw [Complex.cpow_neg, one_div]; push_cast; rfl
  have he : Summable (fun k : ℕ => f (2 * k)) :=
    hf.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hf.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  have hz : riemannZeta s = ∑' n : ℕ, f n := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    refine tsum_congr fun n => ?_
    simp only [hf_def]
    rw [Complex.cpow_neg, one_div]
  have hsplit : ∑' k : ℕ, f (2 * k) + ∑' k : ℕ, f (2 * k + 1) = ∑' n : ℕ, f n :=
    tsum_even_add_odd he ho
  have hodd : ∀ k : ℕ, f (2 * k + 1) = (2 : ℂ) ^ (-s) * f k := by
    intro k
    have e : (((2 * k + 1 : ℕ) : ℂ) + 1) = ((2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) := by
      push_cast; ring
    simp only [hf_def]
    rw [e, Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg, Complex.natCast_mul_natCast_cpow,
      mul_inv]
    push_cast
    rfl
  have hodd_sum : ∑' k : ℕ, f (2 * k + 1) = (2 : ℂ) ^ (-s) * riemannZeta s := by
    simp_rw [hodd]
    rw [tsum_mul_left, ← hz]
  have heta : etaSum s = ∑' k : ℕ, f (2 * k) - ∑' k : ℕ, f (2 * k + 1) := by
    rw [← he.tsum_sub ho]
    rfl
  rw [heta, hodd_sum]
  have : ∑' k : ℕ, f (2 * k) = riemannZeta s - (2 : ℂ) ^ (-s) * riemannZeta s := by
    have h3 := hsplit
    rw [hodd_sum, ← hz] at h3
    linear_combination h3
  rw [this]; ring

lemma norm_etaTerm_le {s : ℂ} (hs : 0 < s.re) (j : ℕ) :
    ‖etaTerm s j‖ ≤ ‖s‖ * (2 * (j : ℝ) + 1) ^ (-s.re - 1) := by
  set a : ℝ := 2 * (j : ℝ) + 1 with ha_def
  have ha : 1 ≤ a := by rw [ha_def]; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  have ha0 : 0 < a := by linarith
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs
  have e1 : (((2 * j : ℕ) : ℂ) + 1) = ((a : ℝ) : ℂ) := by rw [ha_def]; push_cast; ring
  have e2 : (((2 * j + 1 : ℕ) : ℂ) + 1) = ((a + 1 : ℝ) : ℂ) := by rw [ha_def]; push_cast; ring
  have h0 : (0 : ℝ) ∉ uIcc a (a + 1) := by
    rw [uIcc_of_le (by linarith)]
    intro h; linarith [h.1]
  have hint := integral_cpow (a := a) (b := a + 1) (r := -s - 1)
    (Or.inr ⟨by intro h; apply hs0; linear_combination -h, h0⟩)
  rw [show -s - 1 + 1 = -s by ring] at hint
  have hterm : etaTerm s j = s * ∫ x : ℝ in a..(a + 1), (x : ℂ) ^ (-s - 1) := by
    rw [hint, etaTerm, e1, e2]
    field_simp
    ring
  have hbound : ‖∫ x : ℝ in a..(a + 1), (x : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re - 1) * |a + 1 - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le (by linarith)] at hx
    have hx0 : 0 < x := ha0.trans hx.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_nonpos ha0 hx.1.le (by linarith)
  rw [hterm, norm_mul]
  have : |a + 1 - a| = 1 := by simp
  rw [this, mul_one] at hbound
  exact mul_le_mul_of_nonneg_left hbound (norm_nonneg s)

lemma summable_majorant {ε : ℝ} (hε : 0 < ε) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-ε - 1)) := by
  have h1 := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (show -ε - 1 < -1 by linarith))
  refine h1.congr fun n => ?_
  push_cast; rfl

lemma majorant_le {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) (j : ℕ) :
    (2 * (j : ℝ) + 1) ^ (-x - 1) ≤ ((j : ℝ) + 1) ^ (-ε - 1) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  calc (2 * (j : ℝ) + 1) ^ (-x - 1) ≤ (2 * (j : ℝ) + 1) ^ (-ε - 1) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ ((j : ℝ) + 1) ^ (-ε - 1) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

lemma summable_etaTerm {s : ℂ} (hs : 0 < s.re) : Summable (etaTerm s) := by
  refine Summable.of_norm_bounded ((summable_majorant hs).mul_left ‖s‖) fun j => ?_
  exact (norm_etaTerm_le hs j).trans
    (mul_le_mul_of_nonneg_left (majorant_le hs le_rfl j) (norm_nonneg s))

lemma analyticAt_etaSum {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ etaSum z := by
  set U : Set ℂ := {s : ℂ | z.re / 2 < s.re} ∩ Metric.ball 0 (‖z‖ + 1) with hU_def
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hzU : z ∈ U := ⟨by simp only [mem_setOf_eq]; linarith, by simp⟩
  have hε : 0 < z.re / 2 := by positivity
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => ∑' j : ℕ, etaTerm w j) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun j : ℕ => (‖z‖ + 1) * ((j : ℝ) + 1) ^ (-(z.re / 2) - 1))
      ((summable_majorant hε).mul_left _) (fun j => ?_) hU (fun j w hw => ?_)
    · have hc : (((2 * j : ℕ) : ℂ) + 1) ≠ 0 := by
        have : ((2 * j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        simpa using this
      have hc' : (((2 * j + 1 : ℕ) : ℂ) + 1) ≠ 0 := by
        have : ((2 * j + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        simpa using this
      have h1 : Differentiable ℂ (fun w : ℂ => (((2 * j : ℕ) : ℂ) + 1) ^ (-w)) :=
        differentiable_neg.const_cpow (Or.inl hc)
      have h2 : Differentiable ℂ (fun w : ℂ => (((2 * j + 1 : ℕ) : ℂ) + 1) ^ (-w)) :=
        differentiable_neg.const_cpow (Or.inl hc')
      exact (h1.sub h2).differentiableOn
    · have hw1 : z.re / 2 < w.re := hw.1
      have hw2 : ‖w‖ < ‖z‖ + 1 := by simpa using hw.2
      have hpow : 0 ≤ ((j : ℝ) + 1) ^ (-(z.re / 2) - 1) := by positivity
      calc ‖etaTerm w j‖ ≤ ‖w‖ * (2 * (j : ℝ) + 1) ^ (-w.re - 1) :=
            norm_etaTerm_le (hε.trans hw1) j
        _ ≤ ‖w‖ * ((j : ℝ) + 1) ^ (-(z.re / 2) - 1) :=
            mul_le_mul_of_nonneg_left (majorant_le hε hw1.le j) (norm_nonneg w)
        _ ≤ (‖z‖ + 1) * ((j : ℝ) + 1) ^ (-(z.re / 2) - 1) :=
            mul_le_mul_of_nonneg_right hw2.le hpow
  exact hdiff.analyticAt (hU.mem_nhds hzU)

lemma etaSum_ne_zero_of_pos {t : ℝ} (ht : 0 < t) : etaSum (t : ℂ) ≠ 0 := by
  set g : ℕ → ℝ := fun j => (2 * (j : ℝ) + 1) ^ (-t) - (2 * (j : ℝ) + 2) ^ (-t) with hg_def
  have hterm : ∀ j : ℕ, etaTerm (t : ℂ) j = ((g j : ℝ) : ℂ) := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    simp only [etaTerm, hg_def]
    rw [Complex.ofReal_sub, Complex.ofReal_cpow (by linarith), Complex.ofReal_cpow (by linarith)]
    push_cast
    ring_nf
  have hg0 : ∀ j : ℕ, 0 ≤ g j := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    simp only [hg_def]
    have := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < 2 * (j : ℝ) + 1 by linarith)
      (show 2 * (j : ℝ) + 1 ≤ 2 * (j : ℝ) + 2 by linarith) (show -t ≤ 0 by linarith)
    linarith
  have hgpos : 0 < g 0 := by
    simp only [hg_def]
    have := Real.rpow_lt_rpow_of_neg (show (0 : ℝ) < 2 * ((0 : ℕ) : ℝ) + 1 by norm_num)
      (show 2 * ((0 : ℕ) : ℝ) + 1 < 2 * ((0 : ℕ) : ℝ) + 2 by norm_num) (show -t < 0 by linarith)
    linarith
  have hsum : Summable g := by
    have h1 : Summable (fun j : ℕ => ((g j : ℝ) : ℂ)) :=
      (summable_etaTerm (s := (t : ℂ)) (by simpa using ht)).congr hterm
    exact Complex.summable_ofReal.1 h1
  have hval : etaSum (t : ℂ) = ((∑' j : ℕ, g j : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr hterm
  rw [hval]
  exact Complex.ofReal_ne_zero.2 (hsum.tsum_pos hg0 0 hgpos).ne'

/-- `ζ` has no zero on the real segment `(0, 1)`. -/
theorem riemannZeta_ne_zero_of_real_unit {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    riemannZeta (t : ℂ) ≠ 0 := by
  have hF₁ : AnalyticOnNhd ℂ (fun s : ℂ => (s - 1) * etaSum s) {s : ℂ | 0 < s.re} := by
    intro z hz
    have h1 : AnalyticAt ℂ (fun s : ℂ => s - 1) z := analyticAt_id.sub analyticAt_const
    exact h1.mul (analyticAt_etaSum hz)
  have hF₂ : AnalyticOnNhd ℂ (fun s : ℂ => (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta₁ s)
      {s : ℂ | 0 < s.re} := by
    intro z _
    have h1 : Differentiable ℂ (fun s : ℂ => (2 : ℂ) ^ (-s)) :=
      differentiable_neg.const_cpow (Or.inl two_ne_zero)
    have h2 : Differentiable ℂ (fun s : ℂ => (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta₁ s) :=
      ((differentiable_const _).sub ((differentiable_const _).mul h1)).mul
        differentiable_riemannZeta₁
    exact h2.analyticAt z
  have heq : (fun s : ℂ => (s - 1) * etaSum s) =ᶠ[𝓝 (2 : ℂ)]
      fun s : ℂ => (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta₁ s := by
    have hopen : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hopen] with s hs
    have hs1 : s ≠ 1 := by
      intro h; rw [h] at hs; simp at hs
    have hsub : s - 1 ≠ 0 := sub_ne_zero.2 hs1
    rw [etaSum_eq_of_one_lt_re hs, riemannZeta_eq_inv_sub_mul hs1]
    field_simp
  have hEq := hF₁.eqOn_of_preconnected_of_eventuallyEq hF₂
    (convex_halfSpace_re_gt 0).isPreconnected (by simp : (2 : ℂ) ∈ {s : ℂ | 0 < s.re}) heq
  have ht : (t : ℂ) ∈ {s : ℂ | 0 < s.re} := by simpa using ht0
  have h1 := hEq ht
  dsimp only at h1
  have ht1' : (t : ℂ) ≠ 1 := by
    intro h
    have : t = 1 := by exact_mod_cast h
    linarith
  intro hzero
  rw [riemannZeta_eq_inv_sub_mul ht1'] at hzero
  have hζ₁ : riemannZeta₁ (t : ℂ) = 0 := by
    rcases mul_eq_zero.1 hzero with h | h
    · exact absurd h (inv_ne_zero (sub_ne_zero.2 ht1'))
    · exact h
  rw [hζ₁, mul_zero] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact sub_ne_zero.2 ht1' h
  · exact etaSum_ne_zero_of_pos ht0 h

end JustRH
