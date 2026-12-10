import Mathlib
import JustRHLean.WindowCore

/-!
# Paper 1, Lemma 2.2 (cosine blocks) for blocks of integers

`cosine_blocks` (`WindowCore.lean`) treats blocks `m, …, m + N_φ - 1` with `m ≥ 0`.
`cosine_blocks_int` is the printed statement: every block of `N_φ = ⌈2π/φ⌉` consecutive integers
contains `j` with `cos(α + j φ) ≥ 1/2`.
-/

noncomputable section

namespace JustRH

open Real

theorem cosine_blocks_int {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < π / 2) (α : ℝ) (m : ℤ) :
    ∃ j : ℤ, m ≤ j ∧ j < m + (⌈2 * π / φ⌉₊ : ℤ) ∧ 1 / 2 ≤ Real.cos (α + j * φ) := by
  obtain ⟨j, _, hj, hc⟩ := cosine_blocks hφ0 hφ1 (α + m * φ) 0
  refine ⟨m + j, by omega, by omega, ?_⟩
  have : α + ((m + j : ℤ) : ℝ) * φ = α + m * φ + j * φ := by push_cast; ring
  rw [this]
  exact hc

end JustRH
