import JustRHLean.Weights

/-!
# Paper 1, Lemma 5.1 (`lem:weight-count`) as printed

`weight_count` proves the size and translate bounds for a finite commutative group, with the
condition "for sufficiently large `x`" replaced by the hypothesis `κ ≤ 1/2`. `weight_count_at`
is the printed statement: for the field at `x` (`n = 2^e` the least power of two at least
`x^{2+8ε}`, `H` of order `n`), `p = x^{-ε/8}`, and any `T₂ ⊂ H` with `N₂ ≥ n x^{-ε}`, there is a
set `T` with `pn/2 ≤ N_T ≤ 2pn` and `max_s |C_s/(N_T δ₂) - 1| ≤ 4κ`, for every `x ≥ X₀(ε)`.
The conclusion is the predicate `WeightCount ε x T₂ T` that Hypothesis 6.1 uses.
-/

noncomputable section

namespace JustRH

attribute [local instance] Classical.propDecidable

/-- Paper 1, Lemma 5.1. -/
theorem weight_count_at (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x ≥ X₀, ∀ e : ℕ, IsLeastPowTwoExp e (x ^ (2 + 8 * ε)) →
      ∀ T₂ : Finset (AuxH e), (2 : ℝ) ^ e * x ^ (-ε) ≤ T₂.card →
        ∃ T : Finset (AuxH e), WeightCount ε x T₂ T := by
  refine ⟨max 2 (48 * (3 + 8 * ε)), fun x hx e he T₂ hT₂ => ?_⟩
  have hx2 : (2 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx48 : 48 * (3 + 8 * ε) ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  -- the size of `n = 2^e`
  have hXpow : x ≤ x ^ (2 + 8 * ε) := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (2 + 8 * ε) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hn2 : (2 : ℝ) ≤ 2 ^ e := (hx2.trans hXpow).trans he.1
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h] at hn2; norm_num at hn2
    · exact h
  have hnlt : (2 : ℝ) ^ e < 2 * x ^ (2 + 8 * ε) := by
    have h := he.2 (e - 1) (by omega)
    have h2 : (2 : ℝ) ^ e = 2 * 2 ^ (e - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h2]; linarith
  have hcardN : Fintype.card (AuxH e) = 2 ^ e := by
    have := (auxH_cyclic_card e he1).2
    rwa [Nat.card_eq_fintype_card] at this
  have hcard : (Fintype.card (AuxH e) : ℝ) = 2 ^ e := by
    rw [hcardN]; push_cast; rfl
  have hn0 : (0 : ℝ) < 2 ^ e := by positivity
  -- `p = x^{-ε/8}`
  have hp : 0 < x ^ (-(ε / 8)) := Real.rpow_pos_of_pos hx0 _
  have hp1 : x ^ (-(ε / 8)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  -- `T₂` is nonempty and `p N₂ ≥ x²`
  have hxε : 0 < x ^ (-ε) := Real.rpow_pos_of_pos hx0 _
  have hN₂pos : (0 : ℝ) < T₂.card := lt_of_lt_of_le (mul_pos hn0 hxε) hT₂
  have hT₂ne : T₂.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast hN₂pos
  have hμ : x ^ 2 ≤ x ^ (-(ε / 8)) * T₂.card := by
    have h1 : x ^ (-(ε / 8)) * (x ^ (2 + 8 * ε) * x ^ (-ε)) ≤ x ^ (-(ε / 8)) * T₂.card :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right he.1 hxε.le).trans hT₂) hp.le
    have h2 : x ^ (-(ε / 8)) * (x ^ (2 + 8 * ε) * x ^ (-ε)) = x ^ (2 + 55 * ε / 8) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
    have h3 : x ^ (2 : ℝ) ≤ x ^ (2 + 55 * ε / 8) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_two] at h3
    linarith
  -- `log n ≤ (3 + 8ε) x`
  have hlogn : Real.log (2 ^ e) ≤ (3 + 8 * ε) * x := by
    have h1 : Real.log ((2 : ℝ) ^ e) ≤ Real.log (2 * x ^ (2 + 8 * ε)) :=
      Real.log_le_log hn0 hnlt.le
    have h2 : Real.log (2 * x ^ (2 + 8 * ε)) = Real.log 2 + (2 + 8 * ε) * Real.log x := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0]
    have h3 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
    have h4 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have h5 : 0 ≤ Real.log x := Real.log_nonneg hx1
    nlinarith
  have hκ : Real.sqrt (12 * Real.log (Fintype.card (AuxH e)) /
      (x ^ (-(ε / 8)) * T₂.card)) ≤ 1 / 2 := by
    rw [hcard]
    have hμ0 : 0 < x ^ (-(ε / 8)) * (T₂.card : ℝ) := mul_pos hp hN₂pos
    have h1 : 12 * Real.log (2 ^ e) / (x ^ (-(ε / 8)) * T₂.card) ≤ (1 / 2) ^ 2 := by
      rw [div_le_iff₀ hμ0]
      nlinarith
    calc Real.sqrt (12 * Real.log (2 ^ e) / (x ^ (-(ε / 8)) * T₂.card))
        ≤ Real.sqrt ((1 / 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have hn : 2 ≤ Fintype.card (AuxH e) := by
    rw [hcardN]
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he1
  obtain ⟨T, h1, h2, h3⟩ := weight_count T₂ hT₂ne (x ^ (-(ε / 8))) hp hp1 hn hκ
  rw [hcard] at h1 h2 h3
  exact ⟨T, h1, h2, h3⟩

end JustRH
