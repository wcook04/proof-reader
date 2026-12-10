import Mathlib

/-!
# The window step for Proposition 4.2 (long manuscript, Proposition 5.6)

For a complex sequence `a` and a constant `L`, put
`smoothF a L y = ∑_{n ≤ y} a n (y/n - 1) + y L` and `thetaSum a m = ∑_{n ≤ m} a n`. With
`a n = Λ(n) χ(n)` and `L = L'(1,χ)/L(1,χ)` the first function is `G^*_χ`.

`smoothF_div_sub_le` is the summation by parts of identity (5.3) of the long manuscript in a
discrete form: for `1 ≤ y ≤ x`,
`‖F(x)/x - F(y)/y‖ ≤ ∑_{⌊y⌋ ≤ n ≤ ⌊x⌋} ‖Θ(n)‖ / n²`.

`window_det` is the deterministic half of Proposition 5.6. If `‖F(X)‖ ≤ X^{1/2+τ}/4` at the top of
the window and `∑_{⌊Y⌋ ≤ n ≤ ⌊X⌋} ‖Θ(n)‖²/n² ≤ Y^{2τ}/64`, then `‖F(y)‖ ≤ y^{1/2+τ}/2` for every
`y ∈ [Y, X]`. The proof does not use a dyadic decomposition: one weighted sum of `‖Θ(n)‖²`
controls the whole window.

`markov_count` is the counting step: if the mean of `W_q ≥ 0` over a finite family is at most
`V`, at most `V |P| / t` members have `W_q > t`.
-/

noncomputable section

namespace JustRH

open Finset

/-- `Θ(m) = ∑_{n ≤ m} a n`. -/
def thetaSum (a : ℕ → ℂ) (m : ℕ) : ℂ := ∑ n ∈ Icc 1 m, a n

/-- `F(y) = ∑_{n ≤ y} a n (y/n - 1) + y L`. -/
def smoothF (a : ℕ → ℂ) (L : ℂ) (y : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 ⌊y⌋₊, a n * ((y / n - 1 : ℝ) : ℂ)) + (y : ℂ) * L

/-- On `[M, M+1]` the function `F` is `x (A_M + L) - Θ(M)` with `A_M = ∑_{n ≤ M} a n / n`. -/
lemma smoothF_formula (a : ℕ → ℂ) (L : ℂ) (M : ℕ) {x : ℝ} (hx : (M : ℝ) ≤ x)
    (hx' : x ≤ M + 1) :
    smoothF a L x = (x : ℂ) * ((∑ n ∈ Icc 1 M, a n / (n : ℂ)) + L) - thetaSum a M := by
  have key : (∑ n ∈ Icc 1 M, a n * ((x / n - 1 : ℝ) : ℂ)) =
      (x : ℂ) * (∑ n ∈ Icc 1 M, a n / (n : ℂ)) - thetaSum a M := by
    unfold thetaSum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast
    ring
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg M) hx
  rcases lt_or_eq_of_le hx' with hlt | heq
  · have hfl : ⌊x⌋₊ = M := by
      rw [Nat.floor_eq_iff hx0]; exact ⟨hx, hlt⟩
    unfold smoothF
    rw [hfl, key]; ring
  · have hfl : ⌊x⌋₊ = M + 1 := by
      rw [heq]; exact_mod_cast Nat.floor_natCast (M + 1)
    unfold smoothF
    rw [hfl, Finset.sum_Icc_succ_top (by omega), key]
    have hz : ((x / ((M + 1 : ℕ) : ℝ) - 1 : ℝ) : ℂ) = 0 := by
      have hM1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [heq]; push_cast; rw [div_self (by exact_mod_cast hM1)]; simp
    rw [hz]; ring

/-- Two points of one interval `[M, M+1]`, `M ≥ 1`. -/
lemma smoothF_div_sub_unit (a : ℕ → ℂ) (L : ℂ) (M : ℕ) (hM : 1 ≤ M) {y x : ℝ}
    (hy : (M : ℝ) ≤ y) (hyx : y ≤ x) (hx : x ≤ M + 1) :
    ‖smoothF a L x / (x : ℂ) - smoothF a L y / (y : ℂ)‖ ≤ ‖thetaSum a M‖ / (M : ℝ) ^ 2 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hy0 : 0 < y := lt_of_lt_of_le hM0 hy
  have hx0 : 0 < x := lt_of_lt_of_le hy0 hyx
  rw [smoothF_formula a L M (hy.trans hyx) hx, smoothF_formula a L M hy (hyx.trans hx)]
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have e : ((x : ℂ) * ((∑ n ∈ Icc 1 M, a n / (n : ℂ)) + L) - thetaSum a M) / (x : ℂ) -
      ((y : ℂ) * ((∑ n ∈ Icc 1 M, a n / (n : ℂ)) + L) - thetaSum a M) / (y : ℂ) =
      thetaSum a M * (((1 / y - 1 / x : ℝ)) : ℂ) := by
    push_cast; field_simp; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : 0 ≤ 1 / y - 1 / x := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hy0 hyx
  rw [abs_of_nonneg h1]
  have h2 : 1 / y ≤ 1 / (M : ℝ) := one_div_le_one_div_of_le hM0 hy
  have h3 : 1 / ((M : ℝ) + 1) ≤ 1 / x := one_div_le_one_div_of_le hx0 hx
  have h4 : 1 / (M : ℝ) - 1 / ((M : ℝ) + 1) ≤ ((M : ℝ) ^ 2)⁻¹ := by
    rw [div_sub_div _ _ hM0.ne' (by positivity), ← one_div, div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith
  calc ‖thetaSum a M‖ * (1 / y - 1 / x) ≤ ‖thetaSum a M‖ * ((M : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ = ‖thetaSum a M‖ / (M : ℝ) ^ 2 := (div_eq_mul_inv _ _).symm

/-- Summation by parts on `[y, x]`, in discrete form. -/
theorem smoothF_div_sub_le (a : ℕ → ℂ) (L : ℂ) {y x : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x) :
    ‖smoothF a L x / (x : ℂ) - smoothF a L y / (y : ℂ)‖ ≤
      ∑ n ∈ Icc ⌊y⌋₊ ⌊x⌋₊, ‖thetaSum a n‖ / (n : ℝ) ^ 2 := by
  have hy0 : 0 ≤ y := by linarith
  set m := ⌊y⌋₊ with hm
  have hm1 : 1 ≤ m := Nat.floor_pos.2 hy
  have hmy : (m : ℝ) ≤ y := Nat.floor_le hy0
  have hym : y < m + 1 := Nat.lt_floor_add_one y
  have main : ∀ k : ℕ, m ≤ k → ∀ x : ℝ, (k : ℝ) ≤ x → x ≤ k + 1 → y ≤ x →
      ‖smoothF a L x / (x : ℂ) - smoothF a L y / (y : ℂ)‖ ≤
        ∑ n ∈ Icc m k, ‖thetaSum a n‖ / (n : ℝ) ^ 2 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro x _ hx2 hyx'
      rw [Finset.Icc_self, Finset.sum_singleton]
      exact smoothF_div_sub_unit a L m hm1 hmy hyx' hx2
    | succ k hk ih =>
      intro x hx1 hx2 hyx'
      have hk1 : 1 ≤ k + 1 := by omega
      have hmk : ((m : ℝ)) ≤ k := by exact_mod_cast hk
      have hyk : y ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h1 := ih ((k + 1 : ℕ) : ℝ) (by push_cast; linarith) (by push_cast; linarith) hyk
      have h2 := smoothF_div_sub_unit a L (k + 1) hk1 (le_refl _) hx1 hx2
      rw [Finset.sum_Icc_succ_top (by omega)]
      calc ‖smoothF a L x / (x : ℂ) - smoothF a L y / (y : ℂ)‖
          ≤ ‖smoothF a L ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) : ℂ) - smoothF a L y / (y : ℂ)‖ +
              ‖smoothF a L x / (x : ℂ) -
                smoothF a L ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) : ℂ)‖ := by
            rw [add_comm]
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add h1 h2
  have hx0 : 0 ≤ x := hy0.trans hyx
  exact main ⌊x⌋₊ (Nat.floor_le_floor hyx) x (Nat.floor_le hx0) (Nat.lt_floor_add_one x).le hyx

/-- `∑_{m ≤ n ≤ M} 1/n² ≤ 2/m`. -/
lemma sum_inv_sq_le (m : ℕ) (hm : 1 ≤ m) (M : ℕ) :
    ∑ n ∈ Icc m M, 1 / (n : ℝ) ^ 2 ≤ 2 / (m : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases hM : m ≤ M
  · have main : ∀ M : ℕ, m ≤ M → ∑ n ∈ Icc m M, 1 / (n : ℝ) ^ 2 ≤ 2 / (m : ℝ) - 1 / (M : ℝ) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base =>
        rw [Finset.Icc_self, Finset.sum_singleton]
        have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have e : 2 / (m : ℝ) - 1 / (m : ℝ) = 1 / (m : ℝ) := by ring
        rw [e, div_le_div_iff₀ (by positivity) hm0]
        nlinarith
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hk0 : (0 : ℝ) < k := by
          have : 1 ≤ k := le_trans hm hk
          exact_mod_cast this
        have h2 : 1 / (((k + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast
          rw [div_sub_div _ _ hk0.ne' (by positivity), div_le_div_iff₀ (by positivity)
            (by positivity)]
          nlinarith
        linarith
    have := main M hM
    have h0 : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

/-- The deterministic half of Proposition 5.6 of the long manuscript. -/
theorem window_det (a : ℕ → ℂ) (L : ℂ) {Y X τ : ℝ} (hY : 2 ≤ Y) (hτ0 : 0 < τ)
    (hτ : τ ≤ 1 / 2) (hanchor : ‖smoothF a L X‖ ≤ X ^ (1 / 2 + τ) / 4)
    (hW : ∑ n ∈ Icc ⌊Y⌋₊ ⌊X⌋₊, ‖thetaSum a n‖ ^ 2 / (n : ℝ) ^ 2 ≤ Y ^ (2 * τ) / 64) :
    ∀ y ∈ Set.Icc Y X, ‖smoothF a L y‖ ≤ y ^ (1 / 2 + τ) / 2 := by
  intro y hy
  obtain ⟨hYy, hyX⟩ := hy
  have hy0 : 0 < y := by linarith
  have hX0 : 0 < X := by linarith
  have hy1 : 1 ≤ y := by linarith
  set m := ⌊y⌋₊ with hm
  have hm1 : 1 ≤ m := Nat.floor_pos.2 hy1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hym : y < m + 1 := Nat.lt_floor_add_one y
  have hmy : y ≤ 2 * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  -- summation by parts and Cauchy–Schwarz
  have h1 := smoothF_div_sub_le a L hy1 hyX
  have hsub : Icc m ⌊X⌋₊ ⊆ Icc ⌊Y⌋₊ ⌊X⌋₊ :=
    Finset.Icc_subset_Icc_left (Nat.floor_le_floor hYy)
  have hWm : ∑ n ∈ Icc m ⌊X⌋₊, ‖thetaSum a n‖ ^ 2 / (n : ℝ) ^ 2 ≤ y ^ (2 * τ) / 64 := by
    have h2 : ∑ n ∈ Icc m ⌊X⌋₊, ‖thetaSum a n‖ ^ 2 / (n : ℝ) ^ 2 ≤
        ∑ n ∈ Icc ⌊Y⌋₊ ⌊X⌋₊, ‖thetaSum a n‖ ^ 2 / (n : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by positivity
    have h3 : Y ^ (2 * τ) ≤ y ^ (2 * τ) := Real.rpow_le_rpow (by linarith) hYy (by linarith)
    linarith
  have hCS : (∑ n ∈ Icc m ⌊X⌋₊, ‖thetaSum a n‖ / (n : ℝ) ^ 2) ^ 2 ≤
      (y ^ (2 * τ) / 64) * (4 / y) := by
    have h4 := Finset.sum_mul_sq_le_sq_mul_sq (Icc m ⌊X⌋₊)
      (fun n => ‖thetaSum a n‖ / (n : ℝ)) (fun n => 1 / (n : ℝ))
    have e1 : ∀ n ∈ Icc m ⌊X⌋₊, ‖thetaSum a n‖ / (n : ℝ) * (1 / (n : ℝ)) =
        ‖thetaSum a n‖ / (n : ℝ) ^ 2 := fun n _ => by rw [sq]; ring
    have e2 : ∀ n ∈ Icc m ⌊X⌋₊, (‖thetaSum a n‖ / (n : ℝ)) ^ 2 =
        ‖thetaSum a n‖ ^ 2 / (n : ℝ) ^ 2 := fun n _ => by rw [div_pow]
    have e3 : ∀ n ∈ Icc m ⌊X⌋₊, (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) ^ 2 := fun n _ => by
      rw [div_pow, one_pow]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h4
    have h5 : ∑ n ∈ Icc m ⌊X⌋₊, 1 / (n : ℝ) ^ 2 ≤ 4 / y := by
      refine (sum_inv_sq_le m hm1 _).trans ?_
      rw [div_le_div_iff₀ hm0 hy0]; linarith
    have h6 : 0 ≤ ∑ n ∈ Icc m ⌊X⌋₊, ‖thetaSum a n‖ ^ 2 / (n : ℝ) ^ 2 :=
      Finset.sum_nonneg fun n _ => by positivity
    calc (∑ n ∈ Icc m ⌊X⌋₊, ‖thetaSum a n‖ / (n : ℝ) ^ 2) ^ 2
        ≤ (∑ n ∈ Icc m ⌊X⌋₊, ‖thetaSum a n‖ ^ 2 / (n : ℝ) ^ 2) *
            ∑ n ∈ Icc m ⌊X⌋₊, 1 / (n : ℝ) ^ 2 := h4
      _ ≤ (y ^ (2 * τ) / 64) * (4 / y) :=
          mul_le_mul hWm h5 (Finset.sum_nonneg fun n _ => by positivity) (by positivity)
  have hsum : ∑ n ∈ Icc m ⌊X⌋₊, ‖thetaSum a n‖ / (n : ℝ) ^ 2 ≤ y ^ (τ - 1 / 2) / 4 := by
    have h7 : (y ^ (2 * τ) / 64) * (4 / y) = (y ^ (τ - 1 / 2) / 4) ^ 2 := by
      have h8 : y ^ (2 * τ) = y ^ (τ - 1 / 2) * y ^ (τ - 1 / 2) * y := by
        rw [← Real.rpow_add hy0, ← Real.rpow_add_one hy0.ne']; congr 1; ring
      rw [h8]; field_simp; ring
    rw [h7] at hCS
    exact le_of_sq_le_sq hCS (by positivity) |>.trans_eq rfl
  -- the top of the window
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have htop : ‖smoothF a L X / (X : ℂ)‖ ≤ X ^ (τ - 1 / 2) / 4 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX0, div_le_iff₀ hX0]
    have h9 : X ^ (τ - 1 / 2) / 4 * X = X ^ (1 / 2 + τ) / 4 := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add_one hX0.ne']; congr 2; ring
    rw [h9]; exact hanchor
  have hXy : X ^ (τ - 1 / 2) ≤ y ^ (τ - 1 / 2) :=
    Real.rpow_le_rpow_of_nonpos hy0 hyX (by linarith)
  have hg : ‖smoothF a L y / (y : ℂ)‖ ≤ y ^ (τ - 1 / 2) / 2 := by
    have h10 : ‖smoothF a L y / (y : ℂ)‖ ≤ ‖smoothF a L X / (X : ℂ)‖ +
        ‖smoothF a L X / (X : ℂ) - smoothF a L y / (y : ℂ)‖ := by
      have := norm_sub_le (smoothF a L X / (X : ℂ))
        (smoothF a L X / (X : ℂ) - smoothF a L y / (y : ℂ))
      simpa using this
    linarith
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0, div_le_iff₀ hy0] at hg
  have h11 : y ^ (τ - 1 / 2) / 2 * y = y ^ (1 / 2 + τ) / 2 := by
    rw [div_mul_eq_mul_div, ← Real.rpow_add_one hy0.ne']; congr 2; ring
  rw [h11] at hg
  exact hg

/-- The counting step: if `∑_{q ∈ P} W_q ≤ V |P|` with `W_q ≥ 0`, then at most `V |P| / t` of the
`q ∈ P` have `W_q > t`. -/
theorem markov_count {ι : Type*} (P : Finset ι) (W : ι → ℝ) (hW : ∀ q ∈ P, 0 ≤ W q) {V t : ℝ}
    (ht : 0 < t) (hsum : ∑ q ∈ P, W q ≤ V * P.card) :
    (((P.filter fun q => t < W q).card : ℝ)) ≤ V * P.card / t := by
  classical
  rw [le_div_iff₀ ht]
  have h1 : ((P.filter fun q => t < W q).card : ℝ) * t = ∑ q ∈ P.filter fun q => t < W q, t := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ q ∈ P.filter fun q => t < W q, t ≤ ∑ q ∈ P.filter fun q => t < W q, W q :=
    Finset.sum_le_sum fun q hq => (Finset.mem_filter.1 hq).2.le
  have h3 : ∑ q ∈ P.filter fun q => t < W q, W q ≤ ∑ q ∈ P, W q :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ => hW q hq
  linarith

end JustRH
