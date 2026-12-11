import Mathlib

/-!
# The smoothed prime sum
-/


noncomputable section

namespace JustRH

/-- The smoothed prime sum of JustRH, equation (2.1). -/
def G (x : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x / (n : ℝ) - 1))
    - x * Real.log x + (1 + Real.eulerMascheroniConstant) * x

end JustRH
