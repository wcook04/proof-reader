import JustRHLean.SamplingPsi

/-!
# JustRH, Section 2: `eq:sampling-psi` from the truncated explicit formula

The manuscript takes `|ψ(t) - t| ≤ A t^Θ log²(2t)` from von Mangoldt's explicit formula. This file
proves that bound from two named statements.

* `ExplicitFormulaInput`: at a half-integer `x = n + 1/2` there is a height `T` with
  `x ≤ T ≤ 2x` such that `ψ(x) - x + ∑_{|Im ρ| ≤ T} m_ρ x^ρ/ρ` is at most `C log²(2x)` in absolute
  value. The sum is over the nontrivial zeros, with multiplicity `m_ρ`.
* `ZeroReciprocalInput`: `∑_{|Im ρ| ≤ T} m_ρ/|ρ| ≤ C log²(2T)`.

A half-integer is at distance `1/2` from every prime power, and `ψ(t) = ψ(⌊t⌋ + 1/2)`, so the
bound at half-integers gives the bound for every real `t ≥ 2`. The exponent stays `Θ = zeroSup`
because every term of the zero sum has `|x^ρ| ≤ x^Θ`.
-/

noncomputable section

namespace JustRH

open Set Filter Topology
open scoped Chebyshev

/-- The nontrivial zeros of `ζ` with `|Im ρ| ≤ T`. -/
def zeroBox (T : ℝ) : Set ℂ := {ρ : ℂ | NontrivialZetaZero ρ ∧ |ρ.im| ≤ T}

lemma zeroBox_finite (T : ℝ) : (zeroBox T).Finite := by
  refine ((isCompact_closedBall (0 : ℂ) (1 + |T|)).inter_riemannZetaZeros_finite).subset ?_
  rintro ρ ⟨hρ, hT⟩
  refine ⟨?_, hρ.1⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 := Complex.norm_le_abs_re_add_abs_im ρ
  have h2 : |ρ.re| ≤ 1 := by
    rw [abs_of_pos (nontrivialZero_re_pos hρ)]
    exact (nontrivialZero_re_lt_one hρ).le
  linarith [le_abs_self T]

/-- The nontrivial zeros of `ζ` with `|Im ρ| ≤ T`, as a finite set. -/
def zerosUpTo (T : ℝ) : Finset ℂ := (zeroBox_finite T).toFinset

lemma mem_zerosUpTo {T : ℝ} {ρ : ℂ} : ρ ∈ zerosUpTo T ↔ NontrivialZetaZero ρ ∧ |ρ.im| ≤ T :=
  (zeroBox_finite T).mem_toFinset

/-- The multiplicity of a zero of `ζ`. -/
def zeroMult (ρ : ℂ) : ℕ := analyticOrderNatAt riemannZeta ρ

/-- The truncated zero sum `∑_{|Im ρ| ≤ T} m_ρ x^ρ/ρ` of the explicit formula. -/
def zeroSumTrunc (x T : ℝ) : ℂ := ∑ ρ ∈ zerosUpTo T, (zeroMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ

/-- The truncated explicit formula at half-integers, with a height comparable with `x`. -/
def ExplicitFormulaInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∃ T : ℝ, (n : ℝ) + 1 / 2 ≤ T ∧ T ≤ 2 * ((n : ℝ) + 1 / 2) ∧
    ‖((ψ ((n : ℝ) + 1 / 2) - ((n : ℝ) + 1 / 2) : ℝ) : ℂ) + zeroSumTrunc ((n : ℝ) + 1 / 2) T‖ ≤
      C * Real.log (2 * ((n : ℝ) + 1 / 2)) ^ 2

/-- The reciprocal sum over the nontrivial zeros up to height `T`, with multiplicity. -/
def ZeroReciprocalInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ∑ ρ ∈ zerosUpTo T, (zeroMult ρ : ℝ) / ‖ρ‖ ≤ C * Real.log (2 * T) ^ 2

lemma zeroSup_nonneg : 0 ≤ zeroSup := by
  by_cases hne : nontrivialZeroSet.Nonempty
  · linarith [half_le_zeroSup hne]
  · rw [not_nonempty_iff_eq_empty] at hne
    simp [zeroSup, hne]

/-- Every term of the zero sum has `|x^ρ| ≤ x^Θ`. -/
lemma norm_zeroSumTrunc_le {x T : ℝ} (hx : 1 ≤ x) :
    ‖zeroSumTrunc x T‖ ≤ x ^ zeroSup * ∑ ρ ∈ zerosUpTo T, (zeroMult ρ : ℝ) / ‖ρ‖ := by
  have hx0 : 0 < x := by linarith
  rw [zeroSumTrunc, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
  have hρ' := (mem_zerosUpTo.1 hρ).1
  rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have h1 : x ^ ρ.re ≤ x ^ zeroSup := Real.rpow_le_rpow_of_exponent_le hx (le_zeroSup hρ')
  have h2 : 0 ≤ (zeroMult ρ : ℝ) / ‖ρ‖ := by positivity
  calc (zeroMult ρ : ℝ) * x ^ ρ.re / ‖ρ‖ = x ^ ρ.re * ((zeroMult ρ : ℝ) / ‖ρ‖) := by ring
    _ ≤ x ^ zeroSup * ((zeroMult ρ : ℝ) / ‖ρ‖) := mul_le_mul_of_nonneg_right h1 h2

/-- The bound at half-integers. -/
theorem psi_half_integer_bound (hE : ExplicitFormulaInput) (hN : ZeroReciprocalInput) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 2 ≤ n →
      |ψ ((n : ℝ) + 1 / 2) - ((n : ℝ) + 1 / 2)| ≤
        A * ((n : ℝ) + 1 / 2) ^ zeroSup * Real.log (2 * ((n : ℝ) + 1 / 2)) ^ 2 := by
  obtain ⟨CE, hCE, hE⟩ := hE
  obtain ⟨CN, hCN, hN⟩ := hN
  refine ⟨CE + 4 * CN, by positivity, fun n hn => ?_⟩
  obtain ⟨T, hT1, hT2, hbound⟩ := hE n hn
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (n : ℝ) + 1 / 2 := ⟨_, rfl⟩
  rw [← hx] at hT1 hT2 hbound ⊢
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx2 : 2 ≤ x := by rw [hx]; linarith
  have hT : 2 ≤ T := hx2.trans hT1
  have hlog2x : Real.log 2 ≤ Real.log (2 * x) := Real.log_le_log (by norm_num) (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogT : Real.log (2 * T) ≤ 2 * Real.log (2 * x) := by
    have h1 : Real.log (2 * T) ≤ Real.log (2 * (2 * x)) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (2 * (2 * x)) = Real.log 2 + Real.log (2 * x) :=
      Real.log_mul (by norm_num) (by linarith)
    linarith
  have hlogT0 : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hxΘ : 1 ≤ x ^ zeroSup := Real.one_le_rpow (by linarith) zeroSup_nonneg
  have hZ : ‖zeroSumTrunc x T‖ ≤ x ^ zeroSup * (4 * CN * Real.log (2 * x) ^ 2) := by
    refine (norm_zeroSumTrunc_le (by linarith)).trans
      (mul_le_mul_of_nonneg_left ?_ (by linarith))
    refine (hN T hT).trans ?_
    have h3 : Real.log (2 * T) ^ 2 ≤ (2 * Real.log (2 * x)) ^ 2 :=
      pow_le_pow_left₀ hlogT0 hlogT 2
    nlinarith
  have habs : |ψ x - x| = ‖((ψ x - x : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have htri : ‖((ψ x - x : ℝ) : ℂ)‖ ≤
      ‖((ψ x - x : ℝ) : ℂ) + zeroSumTrunc x T‖ + ‖zeroSumTrunc x T‖ := by
    have := norm_sub_le (((ψ x - x : ℝ) : ℂ) + zeroSumTrunc x T) (zeroSumTrunc x T)
    simpa using this
  have hsq : 0 ≤ Real.log (2 * x) ^ 2 := sq_nonneg _
  have h4 : CE * Real.log (2 * x) ^ 2 ≤ x ^ zeroSup * (CE * Real.log (2 * x) ^ 2) :=
    le_mul_of_one_le_left (by positivity) hxΘ
  rw [habs]
  calc ‖((ψ x - x : ℝ) : ℂ)‖ ≤ CE * Real.log (2 * x) ^ 2 +
        x ^ zeroSup * (4 * CN * Real.log (2 * x) ^ 2) := htri.trans (add_le_add hbound hZ)
    _ ≤ (CE + 4 * CN) * x ^ zeroSup * Real.log (2 * x) ^ 2 := by nlinarith

/-- `ψ(t) = ψ(⌊t⌋ + 1/2)`. -/
lemma psi_eq_psi_half_integer {t : ℝ} (ht : 0 ≤ t) :
    ψ t = ψ ((⌊t⌋₊ : ℝ) + 1 / 2) := by
  have h : ⌊(⌊t⌋₊ : ℝ) + 1 / 2⌋₊ = ⌊t⌋₊ := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  rw [Chebyshev.psi_eq_psi_coe_floor t, Chebyshev.psi_eq_psi_coe_floor ((⌊t⌋₊ : ℝ) + 1 / 2), h]

/-- `eq:sampling-psi` from the truncated explicit formula at half-integers and the reciprocal sum
over the zeros. -/
theorem samplingPsiInput_of_explicit_formula (hE : ExplicitFormulaInput)
    (hN : ZeroReciprocalInput) : SamplingPsiInput := by
  intro hΘ1
  obtain ⟨A, hA, hhalf⟩ := psi_half_integer_bound hE hN
  have hΘ0 := zeroSup_nonneg
  refine ⟨8 * A + 1, by positivity, fun t ht => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊t⌋₊ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by linarith
  have hnt : (n : ℝ) ≤ t := by rw [hn]; exact Nat.floor_le ht0
  have htn : t < n + 1 := by rw [hn]; exact Nat.lt_floor_add_one t
  have hn2 : 2 ≤ n := by rw [hn]; exact Nat.le_floor (by exact_mod_cast ht)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (n : ℝ) + 1 / 2 := ⟨_, rfl⟩
  have hψ : ψ t = ψ x := by rw [hx, hn]; exact psi_eq_psi_half_integer ht0
  have hb := hhalf n hn2
  rw [← hx] at hb
  have hx0 : 0 < x := by rw [hx]; positivity
  have hxt : x ≤ 2 * t := by rw [hx]; linarith
  have hxt' : |x - t| ≤ 1 / 2 := by
    rw [abs_le, hx]; constructor <;> linarith
  have hlog4 : 1 ≤ Real.log (2 * t) := by
    have h4 : (1 : ℝ) ≤ Real.log 4 := by
      have h : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_gt_d9
      rw [h]; linarith
    exact h4.trans (Real.log_le_log (by norm_num) (by linarith))
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hx2 : 2 ≤ x := by rw [hx]; linarith
  have hlogx0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hlogx : Real.log (2 * x) ≤ 2 * Real.log (2 * t) := by
    have h1 : Real.log (2 * x) ≤ Real.log (2 * (2 * t)) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (2 * (2 * t)) = Real.log 2 + Real.log (2 * t) :=
      Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 ≤ Real.log (2 * t) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have htΘ : 1 ≤ t ^ zeroSup := Real.one_le_rpow (by linarith) hΘ0
  have hxΘ : x ^ zeroSup ≤ 2 * t ^ zeroSup := by
    calc x ^ zeroSup ≤ (2 * t) ^ zeroSup := Real.rpow_le_rpow hx0.le hxt hΘ0
      _ = 2 ^ zeroSup * t ^ zeroSup := Real.mul_rpow (by norm_num) ht0
      _ ≤ 2 * t ^ zeroSup := by
        have : (2 : ℝ) ^ zeroSup ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hΘ1.le
        rw [Real.rpow_one] at this
        exact mul_le_mul_of_nonneg_right this (by positivity)
  have hsq : Real.log (2 * x) ^ 2 ≤ 4 * Real.log (2 * t) ^ 2 := by
    have := pow_le_pow_left₀ hlogx0 hlogx 2
    nlinarith
  have hsqt : 1 ≤ Real.log (2 * t) ^ 2 := one_le_pow₀ hlog4
  have hmain : A * x ^ zeroSup * Real.log (2 * x) ^ 2 ≤
      8 * A * t ^ zeroSup * Real.log (2 * t) ^ 2 := by
    have h1 : x ^ zeroSup * Real.log (2 * x) ^ 2 ≤
        (2 * t ^ zeroSup) * (4 * Real.log (2 * t) ^ 2) :=
      mul_le_mul hxΘ hsq (sq_nonneg _) (by positivity)
    nlinarith
  have hone : 1 / 2 ≤ t ^ zeroSup * Real.log (2 * t) ^ 2 := by nlinarith
  have htri : |ψ t - t| ≤ |ψ x - x| + |x - t| := by
    rw [hψ]
    have : ψ x - t = (ψ x - x) + (x - t) := by ring
    rw [this]; exact abs_add_le _ _
  calc |ψ t - t| ≤ |ψ x - x| + |x - t| := htri
    _ ≤ A * x ^ zeroSup * Real.log (2 * x) ^ 2 + 1 / 2 := add_le_add hb hxt'
    _ ≤ (8 * A + 1) * t ^ zeroSup * Real.log (2 * t) ^ 2 := by nlinarith

/-- The zero count in a unit interval of heights: the nontrivial zeros with `k < |Im ρ| ≤ k + 1`,
counted with multiplicity, number at most `C log (k + 1)`. -/
def UnitZeroCountInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
    ∑ ρ ∈ zerosUpTo ((k : ℝ) + 1) \ zerosUpTo (k : ℝ), (zeroMult ρ : ℝ) ≤
      C * Real.log ((k : ℝ) + 1)

lemma zerosUpTo_mono {S T : ℝ} (h : S ≤ T) : zerosUpTo S ⊆ zerosUpTo T := by
  intro ρ hρ
  rw [mem_zerosUpTo] at hρ ⊢
  exact ⟨hρ.1, hρ.2.trans h⟩

lemma zero_term_nonneg (ρ : ℂ) : 0 ≤ (zeroMult ρ : ℝ) / ‖ρ‖ := by positivity

/-- The reciprocal sum up to an integer height, from the unit-interval count. -/
lemma zero_reciprocal_nat {C : ℝ} (hC : 0 < C)
    (hU : ∀ k : ℕ, 2 ≤ k →
      ∑ ρ ∈ zerosUpTo ((k : ℝ) + 1) \ zerosUpTo (k : ℝ), (zeroMult ρ : ℝ) ≤
        C * Real.log ((k : ℝ) + 1)) (N : ℕ) (hN : 2 ≤ N) :
    ∑ ρ ∈ zerosUpTo (N : ℝ), (zeroMult ρ : ℝ) / ‖ρ‖ ≤
      ∑ ρ ∈ zerosUpTo (2 : ℝ), (zeroMult ρ : ℝ) / ‖ρ‖ + 2 * C * Real.log N ^ 2 := by
  induction N, hN using Nat.le_induction with
  | base =>
    have : 0 ≤ 2 * C * Real.log ((2 : ℕ) : ℝ) ^ 2 := by positivity
    simpa using this
  | succ N hN ih =>
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hsub : zerosUpTo (N : ℝ) ⊆ zerosUpTo ((N : ℝ) + 1) := zerosUpTo_mono (by linarith)
    have hsplit := Finset.sum_sdiff (f := fun ρ : ℂ => (zeroMult ρ : ℝ) / ‖ρ‖) hsub
    have hshell : ∑ ρ ∈ zerosUpTo ((N : ℝ) + 1) \ zerosUpTo (N : ℝ), (zeroMult ρ : ℝ) / ‖ρ‖ ≤
        C * Real.log ((N : ℝ) + 1) / N := by
      have h1 : ∑ ρ ∈ zerosUpTo ((N : ℝ) + 1) \ zerosUpTo (N : ℝ), (zeroMult ρ : ℝ) / ‖ρ‖ ≤
          ∑ ρ ∈ zerosUpTo ((N : ℝ) + 1) \ zerosUpTo (N : ℝ), (zeroMult ρ : ℝ) / N := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        rw [Finset.mem_sdiff, mem_zerosUpTo, mem_zerosUpTo] at hρ
        have him : (N : ℝ) < |ρ.im| := by
          by_contra h
          exact hρ.2 ⟨hρ.1.1, not_lt.1 h⟩
        have hnorm : (N : ℝ) ≤ ‖ρ‖ := him.le.trans (Complex.abs_im_le_norm ρ)
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hnorm
      rw [← Finset.sum_div] at h1
      exact h1.trans (div_le_div_of_nonneg_right (hU N hN) (by linarith))
    have hlogstep : 1 / ((N : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1) - Real.log N := by
      have h1 := Real.log_le_sub_one_of_pos (x := (N : ℝ) / ((N : ℝ) + 1)) (by positivity)
      rw [Real.log_div (by linarith) (by linarith)] at h1
      have h2 : (N : ℝ) / ((N : ℝ) + 1) - 1 = -(1 / ((N : ℝ) + 1)) := by field_simp; ring
      linarith
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
    have hlogN1 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hmono : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    -- `C log (N+1) / N ≤ 2C (log² (N+1) - log² N)`
    have hinc : C * Real.log ((N : ℝ) + 1) / N ≤
        2 * C * Real.log ((N : ℝ) + 1) ^ 2 - 2 * C * Real.log (N : ℝ) ^ 2 := by
      have h1 : Real.log ((N : ℝ) + 1) / N ≤ 2 * Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have h2 : Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1) ≤
          Real.log ((N : ℝ) + 1) * (Real.log ((N : ℝ) + 1) - Real.log N) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hlogstep hlogN1
      have h3 : C * Real.log ((N : ℝ) + 1) / N = C * (Real.log ((N : ℝ) + 1) / N) := by ring
      rw [h3]
      have h4 : C * (Real.log ((N : ℝ) + 1) / N) ≤
          C * (2 * (Real.log ((N : ℝ) + 1) * (Real.log ((N : ℝ) + 1) - Real.log N))) := by
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        calc Real.log ((N : ℝ) + 1) / N ≤ 2 * Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1) := h1
          _ = 2 * (Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1)) := by ring
          _ ≤ 2 * (Real.log ((N : ℝ) + 1) * (Real.log ((N : ℝ) + 1) - Real.log N)) :=
              mul_le_mul_of_nonneg_left h2 (by norm_num)
      have h5 : 0 ≤ C * (Real.log (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log N)) :=
        mul_nonneg hC.le (mul_nonneg hlogN (sub_nonneg.2 hmono))
      have h6 : C * (2 * (Real.log ((N : ℝ) + 1) * (Real.log ((N : ℝ) + 1) - Real.log N))) =
          2 * C * Real.log ((N : ℝ) + 1) ^ 2 - 2 * C * Real.log (N : ℝ) ^ 2 -
            2 * (C * (Real.log (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log N))) := by ring
      linarith
    push_cast
    linarith

/-- `ZeroReciprocalInput` from the unit-interval zero count. -/
theorem zeroReciprocalInput_of_unit_count (hU : UnitZeroCountInput) : ZeroReciprocalInput := by
  obtain ⟨C, hC, hU⟩ := hU
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : ℝ, S₂ = ∑ ρ ∈ zerosUpTo (2 : ℝ), (zeroMult ρ : ℝ) / ‖ρ‖ := ⟨_, rfl⟩
  have hS₂0 : 0 ≤ S₂ := by rw [hS₂]; exact Finset.sum_nonneg fun ρ _ => zero_term_nonneg ρ
  refine ⟨S₂ + 2 * C, by positivity, fun T hT => ?_⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈T⌉₊ := ⟨_, rfl⟩
  have hTN : T ≤ N := by rw [hNdef]; exact Nat.le_ceil T
  have hNT : (N : ℝ) < T + 1 := by rw [hNdef]; exact Nat.ceil_lt_add_one (by linarith)
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := hT.trans hTN
    exact_mod_cast this
  have h1 : ∑ ρ ∈ zerosUpTo T, (zeroMult ρ : ℝ) / ‖ρ‖ ≤
      ∑ ρ ∈ zerosUpTo (N : ℝ), (zeroMult ρ : ℝ) / ‖ρ‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (zerosUpTo_mono hTN) fun ρ _ _ => zero_term_nonneg ρ
  have h2 := zero_reciprocal_nat hC hU N hN2
  rw [← hS₂] at h2
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hlogN : Real.log (N : ℝ) ≤ Real.log (2 * T) := Real.log_le_log (by linarith) (by linarith)
  have hlog1 : 1 ≤ Real.log (2 * T) := by
    have h4 : (1 : ℝ) ≤ Real.log 4 := by
      have h : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_gt_d9
      rw [h]; linarith
    exact h4.trans (Real.log_le_log (by norm_num) (by linarith))
  have hsq1 : 1 ≤ Real.log (2 * T) ^ 2 := one_le_pow₀ hlog1
  have hsq2 : Real.log (N : ℝ) ^ 2 ≤ Real.log (2 * T) ^ 2 := pow_le_pow_left₀ hlogN0 hlogN 2
  nlinarith

/-- `eq:sampling-psi` from the truncated explicit formula at half-integers and the zero count in
unit intervals of heights. -/
theorem samplingPsiInput_of_explicit_formula_and_count (hE : ExplicitFormulaInput)
    (hU : UnitZeroCountInput) : SamplingPsiInput :=
  samplingPsiInput_of_explicit_formula hE (zeroReciprocalInput_of_unit_count hU)

end JustRH
