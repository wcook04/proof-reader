import JustRHLean.SamplingPsi

/-!
# Endpoint conventions for the truncated explicit formula
-/

noncomputable section

namespace JustRH

open Set Real Filter
open ArithmeticFunction hiding log
open scoped Chebyshev BigOperators

/-- The left-limit Chebyshev sum, excluding the last integer when `x` is an integer. -/
noncomputable def psiLeft (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioo 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k

/-- The midpoint convention used by the truncated explicit formula on `ℝ`. -/
noncomputable def psiZero (x : ℝ) : ℝ :=
  (Chebyshev.psi x + psiLeft x) / 2

lemma psiLeft_nat {n : ℕ} (hn : 1 ≤ n) :
    psiLeft (n : ℝ) = Chebyshev.psi n - ArithmeticFunction.vonMangoldt n := by
  have hset : Finset.Ioo 0 n ∪ {n} = Finset.Ioc 0 n := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Ioo, Finset.mem_singleton, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Ioo 0 n) {n} := by
    exact Finset.disjoint_singleton_right.mpr (by simp)
  rw [Chebyshev.psi, Nat.floor_natCast]
  have hsum := Finset.sum_union (f := fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) hdisj
  rw [hset] at hsum
  simp only [Finset.sum_singleton] at hsum
  dsimp [psiLeft]
  rw [Nat.floor_natCast]
  linarith [hsum]

lemma psiZero_nat {n : ℕ} (hn : 1 ≤ n) :
    psiZero (n : ℝ) = Chebyshev.psi n - (ArithmeticFunction.vonMangoldt n : ℝ) / 2 := by
  dsimp [psiZero]
  rw [psiLeft_nat hn]
  ring

lemma psi_sub_psiZero_nat {n : ℕ} (hn : 1 ≤ n) :
    Chebyshev.psi n - psiZero (n : ℝ) = (ArithmeticFunction.vonMangoldt n : ℝ) / 2 := by
  rw [psiZero_nat hn]
  ring

lemma abs_psi_sub_psiZero_nat_le_log {n : ℕ} (hn : 1 ≤ n) :
    |Chebyshev.psi n - psiZero (n : ℝ)| ≤ Real.log n / 2 := by
  rw [psi_sub_psiZero_nat hn]
  have hΛ0 : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log
    (show (0 : ℝ) ≤ 2 by norm_num)

end JustRH
