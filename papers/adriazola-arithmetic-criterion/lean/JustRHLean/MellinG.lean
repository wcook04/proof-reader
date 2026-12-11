import JustRHLean.WindowCore

/-!
# JustRH, Section 2: the Mellin transform of the smoothed prime sum

For real `s > 1`, `∫_0^∞ G(e^u) e^{-su} du` equals
`-ζ'(s)/ζ(s) · 1/(s(s-1)) - 1/(s-1)² + (1+γ)/(s-1)` (`eq:mellin-transform`), and the integrals
`windowCoeff σ k` are the coefficients of its power series at `σ`.
-/

noncomputable section

namespace JustRH

open Set Real Filter MeasureTheory Topology

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- The term `Λ(n) n^{-s}` of the Dirichlet series of `-ζ'/ζ`. -/
def vmTerm (s : ℝ) (n : ℕ) : ℝ := Λ n * (n : ℝ) ^ (-s)

/-- The Dirichlet series `∑ Λ(n) n^{-s}` for real `s`. -/
def vmSeries (s : ℝ) : ℝ := ∑' n, vmTerm s n

lemma vmTerm_ofReal (s : ℝ) (n : ℕ) :
    ((vmTerm s n : ℝ) : ℂ) = LSeries.term (fun n => (Λ n : ℂ)) s n := by
  rw [LSeries.term_def]
  split_ifs with h
  · subst h; simp [vmTerm]
  · unfold vmTerm
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg,
      Complex.cpow_neg, div_eq_mul_inv]
    simp

lemma summable_vmTerm {s : ℝ} (hs : 1 < s) : Summable (vmTerm s) := by
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (s : ℂ)) (by simpa using hs)
  have h2 : Summable (fun n => ((vmTerm s n : ℝ) : ℂ)) := by
    refine h.congr fun n => ?_
    exact (vmTerm_ofReal s n).symm
  exact Complex.summable_ofReal.1 h2

lemma vmSeries_ofReal {s : ℝ} (hs : 1 < s) :
    ((vmSeries s : ℝ) : ℂ) = -deriv riemannZeta s / riemannZeta s := by
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simpa using hs)]
  unfold vmSeries LSeries
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun n => vmTerm_ofReal s n

/-- The `n`th summand of `G(e^u) e^{-su}`, before the cutoff `u > log n`. -/
def mellinTerm (s : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  Λ n * (1 / (n : ℝ) * exp ((1 - s) * u) - exp ((-s) * u))

lemma mellinTerm_eq (s : ℝ) (n : ℕ) (u : ℝ) :
    mellinTerm s n u = Λ n * (exp u / n - 1) * exp ((-s) * u) := by
  unfold mellinTerm
  have : exp ((1 - s) * u) = exp u * exp ((-s) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

lemma integrableOn_mellinTerm {s : ℝ} (hs : 1 < s) (n : ℕ) (c : ℝ) :
    IntegrableOn (mellinTerm s n) (Ioi c) :=
  (((integrableOn_exp_mul_Ioi (show 1 - s < 0 by linarith) c).const_mul (1 / (n : ℝ))).sub
    (integrableOn_exp_mul_Ioi (show -s < 0 by linarith) c)).const_mul (Λ n)

lemma integral_mellinTerm {s : ℝ} (hs : 1 < s) {n : ℕ} (hn : 0 < n) :
    ∫ u in Ioi (Real.log n), mellinTerm s n u = vmTerm s n / (s * (s - 1)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have i1 := integrableOn_exp_mul_Ioi (show 1 - s < 0 by linarith) (Real.log n)
  have i2 := integrableOn_exp_mul_Ioi (show -s < 0 by linarith) (Real.log n)
  unfold mellinTerm
  rw [integral_const_mul, integral_sub (i1.const_mul _) i2, integral_const_mul,
    integral_exp_mul_Ioi (show 1 - s < 0 by linarith),
    integral_exp_mul_Ioi (show -s < 0 by linarith)]
  have e1 : exp (-s * Real.log n) = (n : ℝ) ^ (-s) := by
    rw [Real.rpow_def_of_pos hn', mul_comm]
  have e2 : exp ((1 - s) * Real.log n) = n * (n : ℝ) ^ (-s) := by
    rw [← e1, show (1 - s) * Real.log n = Real.log n + -s * Real.log n by ring, Real.exp_add,
      Real.exp_log hn']
  rw [e1, e2]
  unfold vmTerm
  have h1 : (1 - s) ≠ 0 := by linarith
  have h2 : s ≠ 0 := by linarith
  have h3 : s - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The `n`th summand of `G(e^u) e^{-su}`. -/
def mellinCut (s : ℝ) (n : ℕ) : ℝ → ℝ := (Ioi (Real.log n)).indicator (mellinTerm s n)

lemma mellinCut_zero (s : ℝ) : mellinCut s 0 = fun _ => 0 := by
  funext u
  simp [mellinCut, mellinTerm, indicator]

lemma mellinCut_nonneg (s : ℝ) (n : ℕ) (u : ℝ) : 0 ≤ mellinCut s n u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mellinCut_zero]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold mellinCut
  refine indicator_nonneg (fun v hv => ?_) u
  rw [mellinTerm_eq]
  have h1 : (n : ℝ) ≤ exp v := by
    rw [← Real.exp_log hn']; exact Real.exp_le_exp.2 (le_of_lt hv)
  have h2 : 0 ≤ exp v / n - 1 := by
    rw [sub_nonneg, one_le_div hn']; exact h1
  exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg h2) (exp_pos _).le

lemma integrableOn_mellinCut {s : ℝ} (hs : 1 < s) (n : ℕ) :
    IntegrableOn (mellinCut s n) (Ioi 0) :=
  ((integrableOn_mellinTerm hs n _).integrable_indicator measurableSet_Ioi).integrableOn

lemma integral_mellinCut {s : ℝ} (hs : 1 < s) (n : ℕ) :
    ∫ u in Ioi 0, mellinCut s n u = vmTerm s n / (s * (s - 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mellinCut_zero]; simp [vmTerm]
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  unfold mellinCut
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, sup_eq_right.2 hlog,
    integral_mellinTerm hs hn]

/-- The prime-sum part of `G(e^u) e^{-su}` as a sum over all `n`. -/
lemma hasSum_mellinCut (s u : ℝ) :
    HasSum (fun n => mellinCut s n u)
      ((∑ n ∈ Finset.Icc 1 ⌊exp u⌋₊, Λ n * (exp u / (n : ℝ) - 1)) * exp ((-s) * u)) := by
  have hx : 0 ≤ exp u := (exp_pos u).le
  have h0 : ∀ n ∉ Finset.Icc 1 ⌊exp u⌋₊, mellinCut s n u = 0 := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [mellinCut_zero]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h1 : ⌊exp u⌋₊ < n := by
      by_contra h
      exact hn (Finset.mem_Icc.2 ⟨hn0, not_lt.1 h⟩)
    have h2 : exp u < n := (Nat.floor_lt hx).1 h1
    have h3 : u < Real.log n := (Real.lt_log_iff_exp_lt hn').2 h2
    exact indicator_of_notMem (by simp only [mem_Ioi, not_lt]; exact h3.le) _
  have h : HasSum (fun n => mellinCut s n u)
      (∑ n ∈ Finset.Icc 1 ⌊exp u⌋₊, mellinCut s n u) := hasSum_sum_of_ne_finset_zero h0
  convert h using 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn.1
  have h1 : (n : ℝ) ≤ exp u := (Nat.le_floor_iff hx).1 hn.2
  have h2 : Real.log n ≤ u := (Real.log_le_iff_le_exp hn').2 h1
  rcases h2.lt_or_eq with h3 | h3
  · unfold mellinCut
    rw [indicator_of_mem (show u ∈ Ioi (Real.log n) from h3), mellinTerm_eq]
  · unfold mellinCut
    rw [indicator_of_notMem (by simp only [mem_Ioi, not_lt]; exact h3.ge)]
    have : exp u = n := by rw [← h3, Real.exp_log hn']
    rw [this, div_self hn'.ne']; ring

/-- The right side of `eq:mellin-transform` for real `s`. -/
def mellinRHS (s : ℝ) : ℝ :=
  vmSeries s / (s * (s - 1)) - 1 / (s - 1) ^ 2 + (1 + Real.eulerMascheroniConstant) / (s - 1)

lemma density_zero (b u : ℝ) : density 0 b u = exp ((-b) * u) := by
  simp [density]

lemma density_one (b u : ℝ) : density 1 b u = u * exp ((-b) * u) := by
  simp [density, mul_comm]

/-- `G(e^u) e^{-su}` split into its three parts. -/
lemma G_exp_mul_density_zero (s u : ℝ) :
    G (exp u) * density 0 s u = (∑' n, mellinCut s n u) - density 1 (s - 1) u +
      (1 + Real.eulerMascheroniConstant) * density 0 (s - 1) u := by
  rw [(hasSum_mellinCut s u).tsum_eq, density_zero, density_one, density_zero]
  unfold G
  rw [Real.log_exp]
  have : exp (-(s - 1) * u) = exp u * exp ((-s) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

/-- `eq:mellin-transform` for real `s > 1`. -/
theorem windowCoeff_zero_eq {s : ℝ} (hs : 1 < s) : windowCoeff s 0 = mellinRHS s := by
  have hs1 : 0 < s - 1 := sub_pos.2 hs
  have hG := integrableOn_windowCoeff hs 0
  have hd1 := integrableOn_density 1 hs1
  have hd0 := (integrableOn_density 0 hs1).const_mul (1 + Real.eulerMascheroniConstant)
  -- the sum over `n`
  have hsum : Summable fun n => ∫ u in Ioi 0, ‖mellinCut s n u‖ := by
    have : (fun n => ∫ u in Ioi 0, ‖mellinCut s n u‖) = fun n => vmTerm s n / (s * (s - 1)) := by
      funext n
      rw [← integral_mellinCut hs n]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      exact Real.norm_of_nonneg (mellinCut_nonneg s n u)
    rw [this]
    exact (summable_vmTerm hs).div_const _
  have hS := hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Ioi 0)) (fun n => integrableOn_mellinCut hs n) hsum
  have hS' : ∫ u in Ioi 0, ∑' n, mellinCut s n u = vmSeries s / (s * (s - 1)) := by
    rw [← hS.tsum_eq]
    unfold vmSeries
    rw [← tsum_div_const]
    exact tsum_congr fun n => integral_mellinCut hs n
  -- integrability of the sum over `n`
  have hA : IntegrableOn (fun u => ∑' n, mellinCut s n u) (Ioi 0) := by
    have h1 : IntegrableOn (fun u => G (exp u) * density 0 s u + density 1 (s - 1) u -
        (1 + Real.eulerMascheroniConstant) * density 0 (s - 1) u) (Ioi 0) :=
      (hG.add hd1).sub hd0
    refine h1.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have := G_exp_mul_density_zero s u
    simp only
    linarith
  unfold windowCoeff
  have hcongr : ∫ u in Ioi 0, G (exp u) * density 0 s u =
      ∫ u in Ioi 0, ((∑' n, mellinCut s n u) - density 1 (s - 1) u +
        (1 + Real.eulerMascheroniConstant) * density 0 (s - 1) u) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ => G_exp_mul_density_zero s u
  have h123 := integral_add (hA.sub hd1) hd0
  have h12 := integral_sub hA hd1
  simp only [Pi.sub_apply] at h123
  rw [hcongr, h123, h12, hS', integral_const_mul, integral_density 1 hs1, integral_density 0 hs1]
  unfold mellinRHS
  have e1 : (s - 1) ^ (-((1 : ℕ) + 1 : ℝ)) = 1 / (s - 1) ^ 2 := by
    rw [Real.rpow_neg hs1.le, show ((1 : ℕ) + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
      one_div]
  have e2 : (s - 1) ^ (-((0 : ℕ) + 1 : ℝ)) = 1 / (s - 1) := by
    rw [Real.rpow_neg hs1.le, show ((0 : ℕ) + 1 : ℝ) = 1 by norm_num, Real.rpow_one, one_div]
  rw [e1, e2]
  ring

/-- The integrals `windowCoeff σ k` are the coefficients of the power series of the Mellin
transform at `σ`: `∫_0^∞ G(e^u) e^{-(σ-w)u} du = ∑ T_k w^k` for `|w| < σ - 1`. -/
theorem hasSum_windowCoeff {σ w : ℝ} (hσ : 1 < σ) (hw : |w| < σ - 1) :
    HasSum (fun k : ℕ => windowCoeff σ k * w ^ k) (windowCoeff (σ - w) 0) := by
  set a : ℝ := σ - 1 with ha_def
  have ha : 0 < a := sub_pos.2 hσ
  have hB := growthB_pos
  have hF_int : ∀ k : ℕ, Integrable (fun u => G (exp u) * density k σ u * w ^ k)
      (volume.restrict (Ioi 0)) := fun k => (integrableOn_windowCoeff hσ k).mul_const _
  have hbound : ∀ k : ℕ, ∫ u in Ioi 0, ‖G (exp u) * density k σ u * w ^ k‖ ≤
      growthB * a⁻¹ * (|w| / a) ^ k := by
    intro k
    have h1 : ∫ u in Ioi 0, ‖G (exp u) * density k σ u * w ^ k‖ ≤
        ∫ u in Ioi 0, growthB * density k a u * |w| ^ k := by
      refine setIntegral_mono_on (hF_int k).norm
        (((integrableOn_density k ha).const_mul growthB).mul_const _) measurableSet_Ioi ?_
      intro u hu
      have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (density_nonneg hu0), abs_pow]
      exact mul_le_mul_of_nonneg_right (abs_G_exp_mul_density_le k hu0) (by positivity)
    have h2 : ∫ u in Ioi 0, growthB * density k a u * |w| ^ k =
        growthB * a⁻¹ * (|w| / a) ^ k := by
      rw [integral_mul_const, integral_const_mul, integral_density k ha, Real.rpow_neg ha.le,
        show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, div_pow,
        pow_succ]
      field_simp
    exact h1.trans_eq h2
  have hF_sum : Summable fun k : ℕ => ∫ u in Ioi 0, ‖G (exp u) * density k σ u * w ^ k‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun u => norm_nonneg _) hbound ?_
    exact (summable_geometric_of_lt_one (by positivity) ((div_lt_one ha).2 hw)).mul_left _
  have hS := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hpt : ∀ u : ℝ, ∑' k : ℕ, G (exp u) * density k σ u * w ^ k =
      G (exp u) * density 0 (σ - w) u := by
    intro u
    have h1 : HasSum (fun k : ℕ => (w * u) ^ k / (k.factorial : ℝ)) (exp (w * u)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (w * u)
    have h2 := h1.mul_left (G (exp u) * exp ((-σ) * u))
    have h3 : (fun k : ℕ => G (exp u) * exp ((-σ) * u) * ((w * u) ^ k / (k.factorial : ℝ))) =
        fun k : ℕ => G (exp u) * density k σ u * w ^ k := by
      funext k; unfold density; rw [mul_pow]; ring
    rw [h3] at h2
    rw [h2.tsum_eq, density_zero, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hint : ∫ u in Ioi 0, ∑' k : ℕ, G (exp u) * density k σ u * w ^ k =
      windowCoeff (σ - w) 0 := by
    unfold windowCoeff
    exact integral_congr_ae (Eventually.of_forall hpt)
  rw [hint] at hS
  convert hS using 1
  funext k
  unfold windowCoeff
  rw [integral_mul_const]

/-- The right side of `eq:mellin-transform` at a real point, written with `ζ`. -/
def zetaF (s : ℝ) : ℝ :=
  (-deriv riemannZeta s / riemannZeta s / ((s : ℂ) * (s - 1)) - 1 / ((s : ℂ) - 1) ^ 2 +
    (1 + (Real.eulerMascheroniConstant : ℂ)) / ((s : ℂ) - 1)).re

lemma mellinRHS_eq_zetaF {s : ℝ} (hs : 1 < s) : mellinRHS s = zetaF s := by
  unfold zetaF
  rw [← vmSeries_ofReal hs]
  have h : ((vmSeries s : ℝ) : ℂ) / ((s : ℂ) * (s - 1)) - 1 / ((s : ℂ) - 1) ^ 2 +
      (1 + (Real.eulerMascheroniConstant : ℂ)) / ((s : ℂ) - 1) = ((mellinRHS s : ℝ) : ℂ) := by
    unfold mellinRHS; push_cast; ring
  rw [h, Complex.ofReal_re]

/-- `eq:mellin-transform` and `eq:coefficient-integral`: for `|w| < σ - 1`, the power series
`∑ T_k w^k` converges to `-ζ'/ζ(s) · 1/(s(s-1)) - 1/(s-1)² + (1+γ)/(s-1)` at `s = σ - w`. -/
theorem hasSum_windowCoeff_zetaF {σ w : ℝ} (hσ : 1 < σ) (hw : |w| < σ - 1) :
    HasSum (fun k : ℕ => windowCoeff σ k * w ^ k) (zetaF (σ - w)) := by
  have hs : 1 < σ - w := by
    have := (abs_lt.1 hw).2; linarith
  rw [← mellinRHS_eq_zetaF hs, ← windowCoeff_zero_eq hs]
  exact hasSum_windowCoeff hσ hw

/-- The expansion `eq:coefficient-poles` as a statement about `ζ` alone. For a zero `ρ₀` of `ζ`
with `Re ρ₀ > θ` and every `δ > 0`, there is a real `σ > 1` with `σ - 1 < r < σ - θ` and
`log (r / (σ - 1)) < δ` such that the coefficients `c k` of the power series of `zetaF` at `σ`
satisfy `r^(k+1) c_k - 2 R cos (α + (k+1) φ) → 0`. -/
def ZetaTaylorInput : Prop :=
  ∀ (theta : ℝ) (ρ₀ : ℂ), 0 ≤ theta → theta < 1 → riemannZeta ρ₀ = 0 → theta < ρ₀.re → ρ₀ ≠ 1 →
    ∀ δ : ℝ, 0 < δ → ∃ σ r R φ α : ℝ, 1 < σ ∧ σ - 1 < r ∧ r < σ - theta ∧
      Real.log (r / (σ - 1)) < δ ∧ 0 < R ∧ 0 < φ ∧ φ < π / 2 ∧
      ∀ c : ℕ → ℝ, (∀ w : ℝ, |w| < σ - 1 → HasSum (fun k : ℕ => c k * w ^ k) (zetaF (σ - w))) →
        Tendsto (fun k : ℕ => r ^ (k + 1) * c k -
          2 * R * cos (α + ((k + 1 : ℕ) : ℝ) * φ)) atTop (𝓝 0)

/-- `PoleCoefficientInput` from the statement `ZetaTaylorInput` about `ζ` alone. -/
theorem poleCoefficientInput_of_zetaTaylor (hZ : ZetaTaylorInput) : PoleCoefficientInput := by
  intro theta ρ₀ h0 h1 hzero hre hne δ hδ
  obtain ⟨σ, r, R, φ, α, hσ, h2, h3, h4, h5, h6, h7, h8⟩ := hZ theta ρ₀ h0 h1 hzero hre hne δ hδ
  exact ⟨σ, r, R, φ, α, hσ, h2, h3, h4, h5, h6, h7,
    h8 (windowCoeff σ) fun w hw => hasSum_windowCoeff_zetaF hσ hw⟩

end JustRH
