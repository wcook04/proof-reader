import JustRHLean.Sampling

/-!
# Supremum of real parts of nontrivial zeta zeros
-/

noncomputable section

namespace JustRH

open Set Real Filter

/-- The nontrivial-zero class used by the fixed `sparse_sampling` statement. -/
def NontrivialZetaZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ (¬∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1

/-- The set of nontrivial zeta zeros. -/
noncomputable def nontrivialZeroSet : Set ℂ := {s | NontrivialZetaZero s}

/-- The supremum of their real parts. -/
noncomputable def zeroSup : ℝ := sSup (Complex.re '' nontrivialZeroSet)

lemma nontrivialZero_re_pos {s : ℂ} (hs : NontrivialZetaZero s) : 0 < s.re := by
  by_contra! hre
  exact hs.2.1 ((riemannZeta_eq_zero_iff_of_re_nonpos hre).mp hs.1)

lemma nontrivialZero_re_lt_one {s : ℂ} (hs : NontrivialZetaZero s) : s.re < 1 := by
  by_contra! hre
  exact riemannZeta_ne_zero_of_one_le_re hre hs.1

lemma nontrivialZero_one_sub {s : ℂ} (hs : NontrivialZetaZero s) :
    NontrivialZetaZero (1 - s) := by
  have hspos := nontrivialZero_re_pos hs
  have hsone := nontrivialZero_re_lt_one hs
  have hsneg : ∀ n : ℕ, s ≠ -n := by
    intro n hn
    have hre : s.re ≤ 0 := by rw [hn]; simp
    linarith
  have hzero : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_one_sub hsneg hs.2.2, hs.1, mul_zero]
  refine ⟨hzero, ?_, ?_⟩
  · intro h
    have hspos' : 0 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    rcases h with ⟨n, hn⟩
    rw [hn] at hspos'
    norm_num at hspos'
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  · intro heq
    have hre := congrArg Complex.re heq
    norm_num at hre
    linarith

lemma zero_re_bddAbove : BddAbove (Complex.re '' nontrivialZeroSet : Set ℝ) := by
  refine ⟨1, ?_⟩
  rintro x ⟨s, hs, rfl⟩
  exact (nontrivialZero_re_lt_one hs).le

lemma le_zeroSup {s : ℂ} (hs : NontrivialZetaZero s) : s.re ≤ zeroSup := by
  exact le_csSup zero_re_bddAbove ⟨s, hs, rfl⟩

lemma zeroSup_le (hne : nontrivialZeroSet.Nonempty) (tau : ℝ)
    (h : ∀ s : ℂ, NontrivialZetaZero s → s.re ≤ tau) : zeroSup ≤ tau := by
  apply csSup_le (hne.image Complex.re)
  rintro x ⟨s, hs, rfl⟩
  exact h s hs

lemma half_le_zeroSup (hne : nontrivialZeroSet.Nonempty) : 1 / 2 ≤ zeroSup := by
  rcases hne with ⟨s, hs⟩
  by_cases h : 1 / 2 ≤ s.re
  · exact h.trans (le_zeroSup hs)
  · have h' : 1 / 2 ≤ (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    exact h'.trans (le_zeroSup (nontrivialZero_one_sub hs))

lemma zeroSup_le_one (hne : nontrivialZeroSet.Nonempty) : zeroSup ≤ 1 := by
  exact zeroSup_le hne 1 fun _ hs => (nontrivialZero_re_lt_one hs).le

/-- Sparse sampling once zero existence and the explicit psi input are supplied. -/
theorem sparse_sampling_of_nonempty_zero_and_psi_bound
    (theta lam κ C K A : ℝ)
    (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hlam : 1 < lam) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hC : 0 < C) (hK : 0 < K) (hA : 0 < A)
    (hne : nontrivialZeroSet.Nonempty) (hψ : SamplingPsiBound A zeroSup)
    (hwindow : ∀ (a b c : ℝ), 0 ≤ a → a < 1 → 1 < b → 0 < c →
      (∀ R : ℝ, ∃ Y ≥ R, ∀ z ∈ Set.Icc Y (Y ^ b), G z ≤ c * z ^ a) →
      ∀ s : ℂ, a < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (h : ∀ Y₀ : ℝ, ∃ Y ≥ Y₀, ∃ (ν : ℕ) (x : ℕ → ℝ),
      x 0 = Y ∧ x ν = Y ^ lam ∧
      (∀ i < ν, x i < x (i + 1) ∧ x (i + 1) - x i ≤ K * x i ^ (1 - κ)) ∧
      (∀ i ≤ ν, G (x i) ≤ C * x i ^ theta)) :
    ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      s.re ≤ theta := by
  apply sparse_sampling_of_analytic_inputs theta lam κ C K A zeroSup
    htheta0 htheta1 hlam hκ0 hκ1 hC hK hA (zeroSup_le_one hne) hψ
  · intro s hs hsneg hs1
    exact le_zeroSup ⟨hs, hsneg, hs1⟩
  · intro tau htau
    exact zeroSup_le hne tau fun s hs => htau s hs.1 hs.2.1 hs.2.2
  · exact hwindow
  · exact h

end JustRH
