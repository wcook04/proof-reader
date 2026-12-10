import Mathlib

/-!
# JustRH, Section 2: three tools from complex analysis

* `exists_analytic_extension`: a function that agrees near every point of a set with an analytic
  function, away from that point, extends to a function that is analytic at every point of the set.
* `exists_coeff_of_differentiableOn`: Cauchy's estimate for the Taylor coefficients on a closed
  disc centered at `0`.
* `coeff_eq_of_hasSum_eq`: two real power series with the same sum on an interval have the same
  coefficients.
-/

noncomputable section

namespace JustRH

open Set Filter Topology Metric

lemma limUnder_eq_of_eventuallyEq {f e : ℂ → ℂ} {y : ℂ} (he : ContinuousAt e y)
    (h : f =ᶠ[𝓝[≠] y] e) : limUnder (𝓝[≠] y) f = e y := by
  refine Tendsto.limUnder_eq ?_
  exact (he.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm

/-- Removable singularities, glued. -/
theorem exists_analytic_extension {f : ℂ → ℂ} {U : Set ℂ}
    (h : ∀ z ∈ U, ∃ e : ℂ → ℂ, AnalyticAt ℂ e z ∧ f =ᶠ[𝓝[≠] z] e) :
    ∃ Q : ℂ → ℂ, (∀ z ∈ U, AnalyticAt ℂ Q z) ∧ ∀ z, ContinuousAt f z → Q z = f z := by
  refine ⟨fun z => limUnder (𝓝[≠] z) f, ?_, ?_⟩
  · intro z hz
    obtain ⟨e, he, hfe⟩ := h z hz
    have h1 : ∀ᶠ y in 𝓝 z, AnalyticAt ℂ e y := he.eventually_analyticAt
    have h2 : ∀ᶠ y in 𝓝 z, y ≠ z → f y = e y := eventually_nhdsWithin_iff.1 hfe
    have h3 : ∀ᶠ y in 𝓝 z, ∀ᶠ x in 𝓝 y, x ≠ z → f x = e x := h2.eventually_nhds
    have key : (fun y => limUnder (𝓝[≠] y) f) =ᶠ[𝓝 z] e := by
      filter_upwards [h1, h3] with y hy1 hy3
      refine limUnder_eq_of_eventuallyEq hy1.continuousAt ?_
      rcases eq_or_ne y z with rfl | hyz
      · exact eventually_nhdsWithin_iff.2 hy3
      · have h4 : ∀ᶠ x in 𝓝 y, x ≠ z := continuousAt_id.eventually_ne hyz
        have h5 : ∀ᶠ x in 𝓝 y, f x = e x := by
          filter_upwards [hy3, h4] with x hx1 hx2 using hx1 hx2
        exact h5.filter_mono nhdsWithin_le_nhds
    exact he.congr key.symm
  · intro z hz
    exact Tendsto.limUnder_eq (hz.tendsto.mono_left nhdsWithin_le_nhds)

/-- Cauchy's estimate for the Taylor coefficients at `0`. -/
theorem exists_coeff_of_differentiableOn {F : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ F (closedBall 0 ρ)) :
    ∃ (q : ℕ → ℂ) (C : ℝ), (∀ k, ‖q k‖ ≤ C * ρ⁻¹ ^ k) ∧
      ∀ w : ℂ, ‖w‖ < ρ → HasSum (fun k : ℕ => q k * w ^ k) (F w) := by
  lift ρ to NNReal using hρ.le
  have hρ' : 0 < ρ := by exact_mod_cast hρ
  have hp := hd.hasFPowerSeriesOnBall hρ'
  refine ⟨fun k => (cauchyPowerSeries F 0 ρ).coeff k,
    (2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖F (circleMap 0 ρ θ)‖, ?_, ?_⟩
  · intro k
    have h1 := norm_cauchyPowerSeries_le F 0 ρ k
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, NNReal.abs_eq] at h1
    exact h1
  · intro w hw
    have hw' : w ∈ Metric.eball (0 : ℂ) ρ := by
      rw [Metric.mem_eball, edist_zero_right]
      exact_mod_cast (show ‖w‖₊ < ρ from hw)
    have h1 := hp.hasSum hw'
    simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, zero_add, smul_eq_mul] at h1
    simpa [mul_comm] using h1

lemma coeff_eq_zero_of_hasSum_zero {d : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : ∀ w : ℝ, |w| < a → HasSum (fun k : ℕ => d k * w ^ k) 0) : ∀ k, d k = 0 := by
  have ha2 : (0 : ℝ) ≤ a / 2 := by positivity
  set r : NNReal := ⟨a / 2, ha2⟩ with hr
  have hrv : (r : ℝ) = a / 2 := rfl
  have hr0 : (0 : ℝ) < r := by rw [hrv]; positivity
  have hra : (r : ℝ) < a := by rw [hrv]; linarith
  set p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ d with hp
  -- the terms at `r` are bounded
  have hsum := (h r (by rw [abs_of_pos hr0]; exact hra)).summable
  obtain ⟨C, hC⟩ := (hsum.tendsto_atTop_zero.abs).bddAbove_range
  have hrad : (r : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound C fun n => ?_
    have := hC (mem_range_self n)
    rw [hp, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    simpa [abs_mul, abs_of_pos hr0] using this
  have hball : HasFPowerSeriesOnBall (fun _ : ℝ => (0 : ℝ)) p 0 r := by
    refine ⟨hrad, by exact_mod_cast hr0, fun {y} hy => ?_⟩
    have hy' : |y| < a := by
      rw [Metric.mem_eball, edist_zero_right] at hy
      have : ‖y‖₊ < r := by exact_mod_cast hy
      have h2 : ‖y‖ < r := this
      rw [Real.norm_eq_abs] at h2
      linarith
    have := h y hy'
    simpa [hp, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using this
  have hzero : p = 0 := HasFPowerSeriesAt.eq_zero (x := (0 : ℝ)) ⟨r, hball⟩
  intro k
  have h1 : p.coeff k = d k := by rw [hp]; exact FormalMultilinearSeries.coeff_ofScalars
  have h2 : p.coeff k = 0 := by rw [hzero]; rfl
  rw [← h1, h2]

/-- Two real power series with the same sum on an interval have the same coefficients. -/
theorem coeff_eq_of_hasSum_eq {c b : ℕ → ℝ} {a : ℝ} {f : ℝ → ℝ} (ha : 0 < a)
    (hc : ∀ w : ℝ, |w| < a → HasSum (fun k : ℕ => c k * w ^ k) (f w))
    (hb : ∀ w : ℝ, |w| < a → HasSum (fun k : ℕ => b k * w ^ k) (f w)) : ∀ k, c k = b k := by
  intro k
  have := coeff_eq_zero_of_hasSum_zero (d := fun k => c k - b k) ha (fun w hw => by
    have := (hc w hw).sub (hb w hw)
    simpa [sub_mul] using this) k
  linarith

end JustRH
