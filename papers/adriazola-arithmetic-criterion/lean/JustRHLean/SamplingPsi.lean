import JustRHLean.ZeroSupremum

/-!
# JustRH, Section 2: the inputs of sparse sampling

`lem:sparse-sampling` uses two results: `eq:sampling-psi`, the bound
`|ψ(t) - t| ≤ A t^Θ log²(2t)` at the supremum `Θ` of the real parts of the nontrivial zeros, and
`thm:window-criterion`.

* `samplingPsiBound_of_one_le` proves `eq:sampling-psi` when `Θ ≥ 1`, from Chebyshev's bound.
* `SamplingPsiInput` is the remaining case `Θ < 1`, which the manuscript takes from von Mangoldt's
  explicit formula.
* `sparse_sampling_of_inputs` proves `lem:sparse-sampling` from `SamplingPsiInput` and
  `WindowCriterionStatement`. A zero in the conclusion gives the nonempty zero set that
  `sparse_sampling_of_nonempty_zero_and_psi_bound` asks for.
-/

noncomputable section

namespace JustRH

open scoped Chebyshev

lemma one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_gt_d9
  rw [h]; linarith

/-- `eq:sampling-psi` for an exponent `Θ ≥ 1`, from Chebyshev's bound `ψ(t) ≤ (log 4 + 4) t`. -/
lemma samplingPsiBound_of_one_le {Θ : ℝ} (hΘ : 1 ≤ Θ) :
    SamplingPsiBound (Real.log 4 + 4) Θ := by
  intro t ht
  have ht0 : 0 < t := by linarith
  have hψ0 := Chebyshev.psi_nonneg t
  have hψ1 := Chebyshev.psi_le_const_mul_self ht0.le
  have h4 := one_le_log_four
  have hlog : 1 ≤ Real.log (2 * t) :=
    h4.trans (Real.log_le_log (by norm_num) (by linarith))
  have hsq : 1 ≤ Real.log (2 * t) ^ 2 := one_le_pow₀ hlog
  have ht1 : t ≤ t ^ Θ := by
    calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ t ^ Θ := Real.rpow_le_rpow_of_exponent_le (by linarith) hΘ
  have habs : |ψ t - t| ≤ (Real.log 4 + 4) * t := by
    rw [abs_le]; constructor <;> nlinarith
  have hc : 0 ≤ Real.log 4 + 4 := by linarith
  calc |ψ t - t| ≤ (Real.log 4 + 4) * t := habs
    _ ≤ (Real.log 4 + 4) * t ^ Θ := mul_le_mul_of_nonneg_left ht1 hc
    _ = (Real.log 4 + 4) * t ^ Θ * 1 := (mul_one _).symm
    _ ≤ (Real.log 4 + 4) * t ^ Θ * Real.log (2 * t) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg hc (Real.rpow_nonneg ht0.le _))

/-- `eq:sampling-psi` in the case `Θ < 1`: the estimate that the manuscript takes from
von Mangoldt's explicit formula. -/
def SamplingPsiInput : Prop :=
  zeroSup < 1 → ∃ A : ℝ, 0 < A ∧ SamplingPsiBound A zeroSup

/-- `eq:sampling-psi` at `Θ = zeroSup`, given the case `Θ < 1`. -/
theorem exists_samplingPsiBound (h : SamplingPsiInput) :
    ∃ A : ℝ, 0 < A ∧ SamplingPsiBound A zeroSup := by
  by_cases h1 : zeroSup < 1
  · exact h h1
  · exact ⟨Real.log 4 + 4, by have := one_le_log_four; linarith,
      samplingPsiBound_of_one_le (not_lt.1 h1)⟩

/-- The statement of `thm:window-criterion`, as in `JustRH.window_criterion`. -/
def WindowCriterionStatement : Prop :=
  ∀ (theta lam C : ℝ), 0 ≤ theta → theta < 1 → 1 < lam → 0 < C →
    (∀ Y₀ : ℝ, ∃ Y ≥ Y₀, ∀ x ∈ Set.Icc Y (Y ^ lam), G x ≤ C * x ^ theta) →
    ∀ s : ℂ, theta < s.re → s ≠ 1 → riemannZeta s ≠ 0

/-- `lem:sparse-sampling` from `eq:sampling-psi` (case `Θ < 1`) and `thm:window-criterion`. -/
theorem sparse_sampling_of_inputs (hψ : SamplingPsiInput) (hW : WindowCriterionStatement)
    (theta lam κ C K : ℝ) (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hlam : 1 < lam) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hC : 0 < C) (hK : 0 < K)
    (h : ∀ Y₀ : ℝ, ∃ Y ≥ Y₀, ∃ (ν : ℕ) (x : ℕ → ℝ),
      x 0 = Y ∧ x ν = Y ^ lam ∧
      (∀ i < ν, x i < x (i + 1) ∧ x (i + 1) - x i ≤ K * x i ^ (1 - κ)) ∧
      (∀ i ≤ ν, G (x i) ≤ C * x i ^ theta)) :
    ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re ≤ theta := by
  intro s hs htriv hs1
  have hne : nontrivialZeroSet.Nonempty := ⟨s, hs, htriv, hs1⟩
  obtain ⟨A, hA, hA'⟩ := exists_samplingPsiBound hψ
  exact sparse_sampling_of_nonempty_zero_and_psi_bound theta lam κ C K A htheta0 htheta1 hlam
    hκ0 hκ1 hC hK hA hne hA' hW h s hs htriv hs1

end JustRH
