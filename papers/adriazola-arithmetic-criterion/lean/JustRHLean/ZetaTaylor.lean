import JustRHLean.MellinG
import JustRHLean.AnalyticTools
import JustRHLean.ZetaLocal
import JustRHLean.ZetaCenter
import JustRHLean.ZetaReal

/-!
# JustRH, Section 2: the expansion `eq:coefficient-poles`

`zetaTaylorInput_of_real_nonvanishing` proves `ZetaTaylorInput` from the fact that `ζ` has no zero
on the real segment `(0, 1)`, and `zetaTaylorInput` is the result. The proof follows the manuscript. At the base point `σ` of
`exists_center` we subtract the two principal parts at `ρ` and `ρ̄`, extend the difference to an
analytic function on a larger disc, and apply Cauchy's estimate.
-/

noncomputable section

namespace JustRH

open Set Filter Topology Metric
open scoped ComplexConjugate

lemma zetaF_eq_re (s : ℝ) : zetaF s = (zetaPhi (s : ℂ)).re := rfl

/-- The Taylor series at `0` of a principal part `a / (D - w)`. -/
lemma hasSum_principal (a : ℂ) {D w : ℂ} (hD : D ≠ 0) (hw : ‖w‖ < ‖D‖) :
    HasSum (fun k : ℕ => a * D⁻¹ ^ (k + 1) * w ^ k) (a / (D - w)) := by
  have hξ : ‖w / D‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hD)]; exact hw
  have h := (hasSum_geometric_of_norm_lt_one hξ).mul_left (a * D⁻¹)
  have hDw : D - w ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    rw [h0] at hw
    exact lt_irrefl _ hw
  convert h using 1
  · funext k
    rw [div_eq_mul_inv, mul_pow, pow_succ]
    ring
  · rw [show (1 : ℂ) - w / D = (D - w) / D by field_simp]
    field_simp

/-- The phase of the two principal parts. With `d = σ - ρ = r e^{-iφ}`, the coefficient of `w^(n-1)`
has real part `r^{-n} |B| cos (arg B + n φ)`, where `B = A + conj A'`. -/
lemma principal_coeff_re {d : ℂ} (A A' : ℂ) (hd : d ≠ 0) (n : ℕ) :
    ‖d‖ ^ n * (A * d⁻¹ ^ n + A' * (conj d)⁻¹ ^ n).re =
      ‖A + conj A'‖ * Real.cos (Complex.arg (A + conj A') + (n : ℝ) * Complex.arg (conj d)) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖d‖ := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact norm_pos_iff.2 hd
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = Complex.arg (conj d) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = Complex.exp (φ * Complex.I) := ⟨_, rfl⟩
  have hcd : conj d = r * E := by
    have := Complex.norm_mul_exp_arg_mul_I (conj d)
    rw [Complex.norm_conj, ← hr, ← hφ, ← hE] at this
    exact this.symm
  have hmc : d * conj d = (r : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hr]; push_cast; rfl
  have hu1 : (r : ℂ) * d⁻¹ = E := by
    rw [hcd] at hmc
    have h2 : (r : ℂ) * (d * E) = r * r := by linear_combination hmc
    have h3 : d * E = r := mul_left_cancel₀ hrC h2
    rw [← h3]; field_simp
  have hu2 : (r : ℂ) * (conj d)⁻¹ = conj E := by
    rw [← hu1]; simp
  have key : ((r ^ n : ℝ) : ℂ) * (A * d⁻¹ ^ n + A' * (conj d)⁻¹ ^ n) =
      A * E ^ n + A' * (conj E) ^ n := by
    rw [← hu2, ← hu1]; push_cast; ring
  have hre : r ^ n * (A * d⁻¹ ^ n + A' * (conj d)⁻¹ ^ n).re =
      (A * E ^ n + A' * (conj E) ^ n).re := by
    rw [← key, Complex.re_ofReal_mul]
  have hconj : (A' * (conj E) ^ n).re = (conj A' * E ^ n).re := by
    rw [← Complex.conj_re]; simp
  have hB : (A * E ^ n + A' * (conj E) ^ n).re = ((A + conj A') * E ^ n).re := by
    rw [Complex.add_re, hconj, add_mul, Complex.add_re]
  have hEn : E ^ n = Complex.exp (((n * φ : ℝ) : ℂ) * Complex.I) := by
    rw [hE, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  obtain ⟨B, hBdef⟩ : ∃ B : ℂ, B = A + conj A' := ⟨_, rfl⟩
  have hpol : B * Complex.exp (((n * φ : ℝ) : ℂ) * Complex.I) =
      (‖B‖ : ℂ) * Complex.exp (((Complex.arg B + n * φ : ℝ) : ℂ) * Complex.I) := by
    rw [show ((Complex.arg B + n * φ : ℝ) : ℂ) * Complex.I =
      (Complex.arg B : ℂ) * Complex.I + ((n * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, ← mul_assoc, Complex.norm_mul_exp_arg_mul_I]
  rw [← hr, hre, hB, hEn, ← hBdef, ← hφ, hpol, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma analyticAt_const_div_sub (a : ℂ) {p z : ℂ} (h : z ≠ p) :
    AnalyticAt ℂ (fun s : ℂ => a / (s - p)) z := by
  have h1 : AnalyticAt ℂ (fun s : ℂ => s - p) z := analyticAt_id.sub analyticAt_const
  have h0 : AnalyticAt ℂ (fun _ : ℂ => a) z := analyticAt_const
  have h2 : z - p ≠ 0 := sub_ne_zero.2 h
  exact h0.div h1 h2

set_option maxHeartbeats 1600000 in
-- one long proof that assembles the local expansions, the extension and Cauchy's estimate
/-- `ZetaTaylorInput` from the nonvanishing of `ζ` on the real segment `(0, 1)`. -/
theorem zetaTaylorInput_of_real_nonvanishing
    (H01 : ∀ t : ℝ, 0 < t → t < 1 → riemannZeta t ≠ 0) : ZetaTaylorInput := by
  intro theta ρ₀ hθ0 _hθ1 hzero hre _hne δ hδ
  obtain ⟨σ, ρ, Rs, hσδ, hρ0, hρim, hρre, hrθ, hrRs, hRsσ, hnear⟩ :=
    exists_center H01 hθ0 hzero hre hδ
  have h1δ : 0 < 1 / δ := by positivity
  have hσ1 : 1 < σ := by linarith
  have hσpos : 0 < σ := by linarith
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d = (σ : ℂ) - ρ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖d‖ := ⟨_, rfl⟩
  have hdre : d.re = σ - ρ.re := by rw [hd]; simp
  have hdim : d.im = -ρ.im := by rw [hd]; simp
  have hd0 : d ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [hdim] at this
    simp at this
    linarith
  have hr0 : 0 < r := by rw [hr]; exact norm_pos_iff.2 hd0
  have har : σ - 1 < r := by
    have h1 := Complex.abs_re_le_norm d
    rw [hdre, ← hr] at h1
    linarith [le_abs_self (σ - ρ.re)]
  rw [← hd, ← hr] at hrθ hrRs
  have hcdre : (conj d).re = σ - ρ.re := by rw [Complex.conj_re, hdre]
  have hcdim : (conj d).im = ρ.im := by rw [Complex.conj_im, hdim, neg_neg]
  have hcd0 : conj d ≠ 0 := by simpa using hd0
  have hcdn : ‖conj d‖ = r := by rw [Complex.norm_conj, hr]
  -- the two poles
  have hρne0 : ρ ≠ 0 := by
    intro h; rw [h] at hρim; simp at hρim
  have hρne1 : ρ ≠ 1 := by
    intro h; rw [h] at hρim; simp at hρim
  obtain ⟨ρc, hρc_def⟩ : ∃ ρc : ℂ, ρc = conj ρ := ⟨_, rfl⟩
  rw [← hρc_def] at hnear
  have hcρim : ρc.im = -ρ.im := by rw [hρc_def]; exact Complex.conj_im ρ
  have hcρne0 : ρc ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [hcρim] at this
    simp at this
    linarith
  have hcρne1 : ρc ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    rw [hcρim] at this
    simp at this
    linarith
  have hρc : ρ ≠ ρc := by
    intro h
    have := congrArg Complex.im h
    rw [hcρim] at this
    linarith
  obtain ⟨m, e, he, hm, hpe⟩ := zetaPhi_principal hρne0 hρne1
  obtain ⟨m', e', he', _, hpe'⟩ := zetaPhi_principal hcρne0 hcρne1
  have hm1 : 1 ≤ m := hm hρ0
  obtain ⟨A, hA⟩ : ∃ A : ℂ, A = -(m : ℂ) / (ρ * (ρ - 1)) := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℂ, A' = -(m' : ℂ) / (ρc * (ρc - 1)) := ⟨_, rfl⟩
  rw [← hA] at hpe
  rw [← hA'] at hpe'
  have hPan : ∀ z : ℂ, z ≠ ρ → z ≠ ρc →
      AnalyticAt ℂ (fun s : ℂ => A / (s - ρ) + A' / (s - ρc)) z := fun z h1 h2 =>
    (analyticAt_const_div_sub A h1).add (analyticAt_const_div_sub A' h2)
  -- the difference extends analytically to the disc of radius `Rs`
  have hloc : ∀ z ∈ ball (σ : ℂ) Rs, ∃ e₀ : ℂ → ℂ, AnalyticAt ℂ e₀ z ∧
      (fun s : ℂ => zetaPhi s - (A / (s - ρ) + A' / (s - ρc))) =ᶠ[𝓝[≠] z] e₀ := by
    intro z hz
    have hzd : ‖(σ : ℂ) - z‖ < Rs := by
      rwa [mem_ball, dist_comm, dist_eq_norm] at hz
    by_cases h1 : z = ρ
    · rw [h1]
      refine ⟨fun s => e s - A' / (s - ρc), he.sub (analyticAt_const_div_sub A' hρc), ?_⟩
      filter_upwards [hpe] with s hs
      rw [hs]; ring
    by_cases h2 : z = ρc
    · rw [h2]
      refine ⟨fun s => e' s - A / (s - ρ), he'.sub (analyticAt_const_div_sub A hρc.symm), ?_⟩
      filter_upwards [hpe'] with s hs
      rw [hs]; ring
    by_cases h3 : z = 1
    · obtain ⟨e₁, he₁, hpe₁⟩ := zetaPhi_at_one
      rw [h3]
      refine ⟨fun s => e₁ s - (A / (s - ρ) + A' / (s - ρc)),
        he₁.sub (hPan 1 hρne1.symm hcρne1.symm), ?_⟩
      filter_upwards [hpe₁] with s hs
      rw [hs]
    · have hz0 : z ≠ 0 := by
        intro h
        rw [h, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσpos] at hzd
        linarith
      have hζz : riemannZeta z ≠ 0 := fun h => by
        rcases hnear z h hzd with h' | h'
        · exact h1 h'
        · exact h2 h'
      exact ⟨_, (analyticAt_zetaPhi hz0 h3 hζz).sub (hPan z h1 h2), Filter.EventuallyEq.rfl⟩
  obtain ⟨Q, hQan, hQeq⟩ := exists_analytic_extension hloc
  -- Cauchy's estimate in the variable `w = σ - s`
  obtain ⟨ρ1, hρ1⟩ : ∃ ρ1 : ℝ, ρ1 = (r + Rs) / 2 := ⟨_, rfl⟩
  have hρ1r : r < ρ1 := by rw [hρ1]; linarith
  have hρ1Rs : ρ1 < Rs := by rw [hρ1]; linarith
  have hρ1pos : 0 < ρ1 := hr0.trans hρ1r
  have hQd : DifferentiableOn ℂ (fun w : ℂ => Q ((σ : ℂ) - w)) (closedBall 0 ρ1) := by
    intro w hw
    have hw' : ‖w‖ ≤ ρ1 := by simpa using hw
    have hmem : (σ : ℂ) - w ∈ ball (σ : ℂ) Rs := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
    have h1 := (hQan _ hmem).differentiableAt
    have h2 : DifferentiableAt ℂ (fun w : ℂ => (σ : ℂ) - w) w :=
      (differentiableAt_const _).sub differentiableAt_id
    exact (h1.comp w h2).differentiableWithinAt
  obtain ⟨q, C, hqC, hqsum⟩ := exists_coeff_of_differentiableOn hρ1pos hQd
  -- the leading coefficient
  have hcA' : conj A' = -(m' : ℂ) / (ρ * (ρ - 1)) := by
    rw [hA', hρc_def]; simp
  have hBval : A + conj A' = -((m : ℂ) + m') / (ρ * (ρ - 1)) := by
    rw [hcA', hA]; ring
  have hBne : A + conj A' ≠ 0 := by
    rw [hBval]
    have hmm : ((m : ℂ) + m') ≠ 0 := by
      have : ((m + m' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      simpa using this
    exact div_ne_zero (neg_ne_zero.2 hmm) (mul_ne_zero hρne0 (sub_ne_zero.2 hρne1))
  have hφ0 : 0 < Complex.arg (conj d) := by
    have h1 : 0 ≤ Complex.arg (conj d) := Complex.arg_nonneg_iff.2 (by rw [hcdim]; exact hρim.le)
    have h2 : Complex.arg (conj d) ≠ 0 := by
      intro h
      have := (Complex.arg_eq_zero_iff.1 h).2
      rw [hcdim] at this
      linarith
    exact lt_of_le_of_ne h1 (Ne.symm h2)
  have hφ1 : Complex.arg (conj d) < Real.pi / 2 := by
    have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hcdre]; linarith : 0 < (conj d).re))
    exact (abs_lt.1 this).2
  have hlog : Real.log (r / (σ - 1)) < δ := by
    have hσ1' : 0 < σ - 1 := sub_pos.2 hσ1
    have h1 : r / (σ - 1) < 1 + 1 / (σ - 1) := by
      rw [div_lt_iff₀ hσ1']
      have : (1 + 1 / (σ - 1)) * (σ - 1) = σ := by field_simp; ring
      rw [this]; linarith
    have h2 : Real.log (r / (σ - 1)) < Real.log (1 + 1 / (σ - 1)) :=
      Real.log_lt_log (div_pos hr0 hσ1') h1
    have h3 : Real.log (1 + 1 / (σ - 1)) ≤ 1 / (σ - 1) := by
      have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (σ - 1)) (by positivity)
      linarith
    have h4 : 1 / (σ - 1) < δ := by
      rw [div_lt_iff₀ hσ1']
      have h5 : 1 / δ < σ - 1 := by linarith
      rw [div_lt_iff₀ hδ] at h5
      linarith
    linarith
  refine ⟨σ, r, ‖A + conj A'‖ / 2, Complex.arg (conj d), Complex.arg (A + conj A'), hσ1, har, hrθ,
    hlog, by have := norm_pos_iff.2 hBne; positivity, hφ0, hφ1, ?_⟩
  intro c hc
  -- the power series of `zetaF (σ - w)` from the three pieces
  have hb : ∀ w : ℝ, |w| < σ - 1 → HasSum (fun k : ℕ =>
      (q k + A * d⁻¹ ^ (k + 1) + A' * (conj d)⁻¹ ^ (k + 1)).re * w ^ k) (zetaF (σ - w)) := by
    intro w hw
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = σ - w := ⟨_, rfl⟩
    have hs1 : 1 < s := by
      have := (abs_lt.1 hw).2
      rw [hs]; linarith
    have hwr : ‖(w : ℂ)‖ < r := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    have e1 : (σ : ℂ) - (w : ℂ) = (s : ℂ) := by rw [hs]; push_cast; ring
    have e2 : d - (w : ℂ) = (s : ℂ) - ρ := by rw [hs, hd]; push_cast; ring
    have e3 : conj d - (w : ℂ) = (s : ℂ) - ρc := by rw [hs, hd, hρc_def]; simp; ring
    have hsρ : (s : ℂ) ≠ ρ := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith
    have hscρ : (s : ℂ) ≠ ρc := by
      intro h
      have := congrArg Complex.im h
      rw [hcρim] at this
      simp at this
      linarith
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    have hs1' : (s : ℂ) ≠ 1 := by
      intro h
      have : s = 1 := by exact_mod_cast h
      linarith
    have hζs : riemannZeta s ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by rw [Complex.ofReal_re]; exact hs1.le)
    have hcont : ContinuousAt (fun s : ℂ => zetaPhi s - (A / (s - ρ) + A' / (s - ρc))) s :=
      ((analyticAt_zetaPhi hs0 hs1' hζs).sub (hPan _ hsρ hscρ)).continuousAt
    have hQs := hQeq _ hcont
    have S1 := hqsum (w : ℂ) (hwr.trans hρ1r)
    have S2 := hasSum_principal A (w := (w : ℂ)) hd0 (by rw [← hr]; exact hwr)
    have S3 := hasSum_principal A' (w := (w : ℂ)) hcd0 (by rw [hcdn]; exact hwr)
    have hsum := (S1.add S2).add S3
    have hval : Q ((σ : ℂ) - w) + A / (d - w) + A' / (conj d - w) = zetaPhi s := by
      rw [e1, e2, e3, hQs]; ring
    rw [hval] at hsum
    have hre' := Complex.reCLM.hasSum hsum
    rw [← hs, zetaF_eq_re]
    convert hre' using 1
    · funext k
      simp only [Complex.reCLM_apply]
      rw [← add_mul, ← add_mul, ← Complex.ofReal_pow, Complex.re_mul_ofReal]
    · rfl
  have hcb := coeff_eq_of_hasSum_eq (sub_pos.2 hσ1) hc hb
  have hform : ∀ k : ℕ, r ^ (k + 1) * c k - 2 * (‖A + conj A'‖ / 2) *
      Real.cos (Complex.arg (A + conj A') + ((k + 1 : ℕ) : ℝ) * Complex.arg (conj d)) =
      r ^ (k + 1) * (q k).re := by
    intro k
    have h1 := principal_coeff_re A A' hd0 (k + 1)
    rw [← hr] at h1
    rw [hcb k, add_assoc, Complex.add_re, mul_add, h1]
    ring
  have hlim : Tendsto (fun k : ℕ => r ^ (k + 1) * (q k).re) atTop (𝓝 0) := by
    have hgeo : Tendsto (fun k : ℕ => C * r * (r / ρ1) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one hρ1pos).2 hρ1r)).const_mul (C * r)
    refine squeeze_zero_norm (fun k => ?_) hgeo
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr0 _)]
    have h1 : |(q k).re| ≤ C * ρ1⁻¹ ^ k := (Complex.abs_re_le_norm _).trans (hqC k)
    calc r ^ (k + 1) * |(q k).re| ≤ r ^ (k + 1) * (C * ρ1⁻¹ ^ k) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C * r * (r / ρ1) ^ k := by rw [pow_succ, div_eq_mul_inv, mul_pow]; ring
  exact (tendsto_congr hform).2 hlim

/-- The expansion `eq:coefficient-poles`, in the form `ZetaTaylorInput`. -/
theorem zetaTaylorInput : ZetaTaylorInput :=
  zetaTaylorInput_of_real_nonvanishing fun _ h0 h1 => riemannZeta_ne_zero_of_real_unit h0 h1

end JustRH
