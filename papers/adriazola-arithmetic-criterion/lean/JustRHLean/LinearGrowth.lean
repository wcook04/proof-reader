import JustRHLean.PrimeSum

/-!
# JustRH, Section 2: linear growth of the smoothed prime sum

Mertens' estimate `∑_{n ≤ N} Λ(n)/n = log N + O(1)` and the bound `|G(x)| ≤ B x` for `x ≥ 1`
(`eq:linear-growth`).
-/

noncomputable section

namespace JustRH

open Finset ArithmeticFunction

/-- `∑_{n ≤ N} log n = ∑_{n ≤ N} Λ(n) ⌊N/n⌋`. -/
lemma sum_log_eq_sum_vonMangoldt (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Real.log n = ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by
  have h := sum_Ioc_mul_zeta_eq_sum (R := ℝ) Λ N
  rw [← h]
  refine sum_congr rfl fun n _ => ?_
  have h2 : ((Λ * (zeta : ArithmeticFunction ℝ)) n) = ArithmeticFunction.log n := by
    rw [vonMangoldt_mul_zeta]
  rw [h2, log_apply]

lemma sum_log_le (N : ℕ) : ∑ n ∈ Ioc 0 N, Real.log n ≤ N * Real.log N := by
  calc ∑ n ∈ Ioc 0 N, Real.log n ≤ ∑ _n ∈ Ioc 0 N, Real.log N := by
        refine sum_le_sum fun n hn => ?_
        rw [mem_Ioc] at hn
        exact Real.log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2)
    _ = N * Real.log N := by simp

lemma sum_log_ge (N : ℕ) : N * Real.log N - N ≤ ∑ n ∈ Ioc 0 N, Real.log n := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hI : Ioc 0 (N + 1) = insert (N + 1) (Ioc 0 N) := by
      ext n; simp only [mem_Ioc, mem_insert]; omega
    rw [hI, sum_insert (by simp)]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : Real.log ((N + 1 : ℕ) : ℝ) - Real.log N ≤ 1 / N := by
      rw [← Real.log_div (by positivity) hN'.ne']
      have := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
      have h2 : ((N + 1 : ℕ) : ℝ) / N - 1 = 1 / N := by
        push_cast; field_simp; ring
      linarith
    have h3 : (N : ℝ) * (Real.log ((N + 1 : ℕ) : ℝ) - Real.log N) ≤ 1 := by
      calc (N : ℝ) * (Real.log ((N + 1 : ℕ) : ℝ) - Real.log N) ≤ N * (1 / N) :=
            mul_le_mul_of_nonneg_left h1 hN'.le
        _ = 1 := by field_simp
    push_cast at h3 ⊢
    nlinarith

lemma sum_vonMangoldt_Ioc_le (N : ℕ) : ∑ n ∈ Ioc 0 N, Λ n ≤ (Real.log 4 + 4) * N := by
  have h := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (Nat.cast_nonneg N)
  rwa [Chebyshev.psi, Nat.floor_natCast] at h

/-- Mertens' estimate, upper half. -/
lemma mertens_upper {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Ioc 0 N, Λ n / n ≤ Real.log N + (Real.log 4 + 4) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∑ n ∈ Ioc 0 N, (N * (Λ n / n) - Λ n) ≤ ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by
    refine sum_le_sum fun n hn => ?_
    rw [mem_Ioc] at hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn.1
    have h2 : (N : ℝ) / n - 1 < ((N / n : ℕ) : ℝ) := by
      have := Nat.sub_one_lt_floor ((N : ℝ) / n)
      rwa [Nat.floor_div_eq_div] at this
    have h3 : (N : ℝ) * (Λ n / n) - Λ n = Λ n * ((N : ℝ) / n - 1) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2.le vonMangoldt_nonneg
  rw [sum_sub_distrib, ← mul_sum, ← sum_log_eq_sum_vonMangoldt] at h1
  have h4 := sum_log_le N
  have h5 := sum_vonMangoldt_Ioc_le N
  have h6 : (N : ℝ) * ∑ n ∈ Ioc 0 N, Λ n / n ≤ N * (Real.log N + (Real.log 4 + 4)) := by
    nlinarith
  exact le_of_mul_le_mul_left h6 hN'

/-- Mertens' estimate, lower half. -/
lemma mertens_lower {N : ℕ} (hN : 1 ≤ N) :
    Real.log N - 1 ≤ ∑ n ∈ Ioc 0 N, Λ n / n := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) ≤ ∑ n ∈ Ioc 0 N, N * (Λ n / n) := by
    refine sum_le_sum fun n hn => ?_
    have h2 : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n := Nat.cast_div_le
    have h3 : (N : ℝ) * (Λ n / n) = Λ n * ((N : ℝ) / n) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2 vonMangoldt_nonneg
  rw [← mul_sum, ← sum_log_eq_sum_vonMangoldt] at h1
  have h4 := sum_log_ge N
  have h6 : (N : ℝ) * (Real.log N - 1) ≤ N * ∑ n ∈ Ioc 0 N, Λ n / n := by nlinarith
  exact le_of_mul_le_mul_left h6 hN'

/-- The constant in `eq:linear-growth`. -/
def growthB : ℝ := Real.log 4 + 6

lemma growthB_pos : 0 < growthB := by
  have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold growthB; linarith

lemma G_eq (x : ℝ) :
    G x = x * ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n - ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n - x * Real.log x +
      (1 + Real.eulerMascheroniConstant) * x := by
  unfold G
  have hI : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext n; simp [Nat.succ_le_iff]
  rw [hI, mul_sum, ← sum_sub_distrib]
  congr 2
  refine sum_congr rfl fun n _ => ?_
  ring

/-- `eq:linear-growth`: `|G(x)| ≤ B x` for `x ≥ 1`. -/
theorem abs_G_le {x : ℝ} (hx : 1 ≤ x) : |G x| ≤ growthB * x := by
  have hx0 : 0 < x := by linarith
  set N := ⌊x⌋₊ with hNdef
  have hN : 1 ≤ N := Nat.le_floor (by simpa using hx)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hlogle : Real.log N ≤ Real.log x := Real.log_le_log (by linarith) hNx
  have hlogge : Real.log x - Real.log 2 ≤ Real.log N := by
    rw [← Real.log_div hx0.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hup := mertens_upper hN
  have hlo := mertens_lower hN
  have hψ0 : 0 ≤ ∑ n ∈ Ioc 0 N, Λ n := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hψ1 := sum_vonMangoldt_Ioc_le N
  have hγ0 := Real.one_half_lt_eulerMascheroniConstant
  have hγ1 := Real.eulerMascheroniConstant_lt_two_thirds
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  rw [G_eq, abs_le]
  unfold growthB
  constructor
  · have h1 : x * (Real.log N - 1) ≤ x * ∑ n ∈ Ioc 0 N, Λ n / n :=
      mul_le_mul_of_nonneg_left hlo hx0.le
    have h2 : x * (Real.log x - Real.log 2) ≤ x * Real.log N :=
      mul_le_mul_of_nonneg_left hlogge hx0.le
    have h3 : (Real.log 4 + 4) * N ≤ (Real.log 4 + 4) * x :=
      mul_le_mul_of_nonneg_left hNx (by linarith)
    have h4 : x * Real.log 2 ≤ x * 1 := mul_le_mul_of_nonneg_left hl2 hx0.le
    nlinarith
  · have h1 : x * ∑ n ∈ Ioc 0 N, Λ n / n ≤ x * (Real.log N + (Real.log 4 + 4)) :=
      mul_le_mul_of_nonneg_left hup hx0.le
    have h2 : x * Real.log N ≤ x * Real.log x := mul_le_mul_of_nonneg_left hlogle hx0.le
    nlinarith

end JustRH
