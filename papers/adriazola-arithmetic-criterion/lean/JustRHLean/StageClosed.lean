import Mathlib
import JustRHLean.Stage1
import JustRHLean.Stage2
import JustRHLean.RealTwist

/-!
# The stage inputs of Proposition 4.2 (long manuscript, Theorems 5.10 and 5.12)

`Stage1InputA ε J a` and `Stage2InputA ε J a` are `Stage1Input ε J` and `Stage2Input ε J` of
`AuxiliaryField.lean` with the range of `log q` scaled by `a`:
`a Y^{ε/5}/2 < log q ≤ a Y^{ε/5}`. For `a = 1` they are the original statements.

* `stage1InputA`: `Stage1InputA ε J a` for `0 < ε ≤ 1/4`, `J > 1`, `0 < a ≤ 1`.
* `stage1Input`: `Stage1Input ε J` (the case `a = 1`).
* `stage2InputA`: `Stage2InputA ε J a` for `0 < ε ≤ 1/4`, `J > 1`, `0 < a ≤ 1`, `a J² ≤ 2`.

The pair `(Stage1InputA, Stage2InputA)` with `a = 1/J²` is what `field_window` uses. The condition
`a J² ≤ 2` comes from the hypothesis `(1/4) log² x · log m₀ ≤ log X` of the upstream theorems
`twist_bound` and `mean_square_of_pnt_progressions`, applied at the top `x = Y^J` of the window
with `m₀ = 16 q`. `Stage2Input ε J` itself (`a = 1`) follows from `stage2InputA` when `J² ≤ 2`.

`factor_tw` and `real_prim_two_pow_le_eight` identify the real primitive characters of the
relevant conductors with twists `tw θ q`, `tw θ d`, so the zero-free boxes of the family theorems
give `RealZeroFree` with the margin `1/400`.
-/

noncomputable section

namespace JustRH

open DirichletCharacter
open Formalism.HermitianLattices.ZeroFreeRegionGL2

/-- `Stage1Input` with the range of `log q` scaled by `a`. -/
def Stage1InputA (ε J a : ℝ) : Prop :=
  ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, ∃ q : ℕ, ∃ _ : Fact q.Prime, q % 8 = 3 ∧
    a * Y ^ (ε / 5) / 2 < Real.log q ∧ Real.log q ≤ a * Y ^ (ε / 5) ∧
    (∀ y ∈ Set.Icc Y (Y ^ J), ‖Geta (chiNeg q) y‖ ≤ y ^ (1 / 2 + ε)) ∧
    RealZeroFree q q

/-- `Stage2Input` with the range of `log q` scaled by `a`. -/
def Stage2InputA (ε J a : ℝ) : Prop :=
  ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, ∀ q : ℕ, ∀ _ : Fact q.Prime, q % 8 = 3 →
    a * Y ^ (ε / 5) / 2 < Real.log q → Real.log q ≤ a * Y ^ (ε / 5) →
    ∃ d : ℕ, ∃ _ : Fact d.Prime, d % 16 = 7 ∧ q ∣ d + 1 ∧
      Y ^ (ε / 5) * Real.log Y ^ 2 / 2 < Real.log d ∧ Real.log d ≤ Y ^ (ε / 5) * Real.log Y ^ 2 ∧
      (∀ y ∈ Set.Icc Y (Y ^ J),
        ‖Geta (chiNeg d) y‖ ≤ y ^ (1 / 2 + ε) ∧ ‖Geta (chiNegProd q d) y‖ ≤ y ^ (1 / 2 + ε)) ∧
      RealZeroFree (q * d) d

lemma dvd_eight_of_two_pow {t j : ℕ} (htj : t ∣ 2 ^ j) (ht8 : t ≤ 8) : t ∣ 8 := by
  obtain ⟨m, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 htj
  have hm : m ≤ 3 := by
    by_contra h
    have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right two_pos (by omega)
    omega
  have : 2 ^ m ∣ 2 ^ 3 := pow_dvd_pow 2 hm
  simpa using this

theorem stage1InputA (ε J a : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (hJ : 1 < J) (ha : 0 < a)
    (ha1 : a ≤ 1) : Stage1InputA ε J a := by
  obtain ⟨Y₀, h⟩ := stage1_family ε J a hε hε1 hJ ha ha1
  refine ⟨Y₀, fun Y hY => ?_⟩
  obtain ⟨q, hF, hq8, hlo, hhi, hgood, hwin⟩ := h Y hY
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hF.out.pos
  refine ⟨q, hF, hq8, ?_, ?_, ?_, ?_⟩
  · have h1 : Real.log (Real.exp (a * Y ^ (ε / 5)) ^ (1 / 2 : ℝ)) < Real.log q :=
      Real.log_lt_log (Real.rpow_pos_of_pos (Real.exp_pos _) _) hlo
    rw [Real.log_rpow (Real.exp_pos _), Real.log_exp] at h1
    linarith
  · have h1 := Real.log_le_log hq0 hhi
    rwa [Real.log_exp] at h1
  · intro y hy
    rw [Geta_chiNeg_eq]
    exact hwin y hy
  · intro N _ χ hp hr hj hqN β hβ1 _
    obtain ⟨j, hj⟩ := hj
    obtain ⟨t, rfl⟩ : ∃ t, N = t * q := by
      obtain ⟨t, ht⟩ := hqN
      exact ⟨t, by rw [ht, mul_comm]⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact (NeZero.ne (0 * q)) (zero_mul q)
    haveI : NeZero t := ⟨ht0⟩
    have htj : t ∣ 2 ^ j := Nat.dvd_of_mul_dvd_mul_right hF.out.pos hj
    have hq2 : q ≠ 2 := by
      intro h
      rw [h] at hq8
      norm_num at hq8
    have hcop : Nat.Coprime t q := by
      have : Nat.Coprime (2 ^ j) q :=
        Nat.Coprime.pow_left j ((Nat.coprime_primes Nat.prime_two hF.out).2 (Ne.symm hq2))
      exact this.coprime_dvd_left htj
    obtain ⟨θ, hθp, hθ2, rfl⟩ := factor_tw (by omega) hcop χ hp hr
    have ht8 : t ≤ 8 := real_prim_two_pow_le_eight θ hθp (real_of_sq_eq_one hθ2) j htj
    have hg := hgood t θ (dvd_eight_of_two_pow htj ht8) hθp hθ2
    refine hg.2.2.2 (β : ℂ) (by simpa using hβ1) ?_
    simp only [Complex.ofReal_im, abs_zero]
    positivity

theorem stage1Input (ε J : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (hJ : 1 < J) : Stage1Input ε J := by
  obtain ⟨Y₀, h⟩ := stage1InputA ε J 1 hε hε1 hJ one_pos le_rfl
  refine ⟨Y₀, fun Y hY => ?_⟩
  obtain ⟨q, hF, hq8, hlo, hhi, hwin, hRZ⟩ := h Y hY
  rw [one_mul] at hlo hhi
  exact ⟨q, hF, hq8, hlo, hhi, hwin, hRZ⟩

lemma chiNegProd_eq_tw (q d : ℕ) [Fact q.Prime] [Fact d.Prime] :
    chiNegProd q d = tw (chiNeg q) d := rfl

lemma Geta_chiNegProd_eq (q d : ℕ) [Fact q.Prime] [Fact d.Prime] (y : ℝ) :
    Geta (chiNegProd q d) y = Gchi (tw (tw one1 q) d) y := by
  have h : Geta (tw (tw one1 q) d) y = Geta (tw (chiNeg q) d) y := by
    refine Geta_congr_level (by rw [one_mul]) (tw (tw one1 q) d) (tw (chiNeg q) d) (fun n => ?_) y
    rw [twist_evaluation_formula (1 * q) (tw one1 q) d n, twist_evaluation_formula q (chiNeg q) d n,
      tw_one1_apply]
  rw [chiNegProd_eq_tw, ← h]
  rfl

theorem stage2InputA (ε J a : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (hJ : 1 < J) (ha : 0 < a)
    (ha1 : a ≤ 1) (haJ : a * J ^ 2 ≤ 2) : Stage2InputA ε J a := by
  obtain ⟨Y₀, h⟩ := stage2_family ε J a hε hε1 hJ ha ha1 haJ
  refine ⟨max Y₀ (Real.exp 2), fun Y hY q hFq hq8 hqlo hqhi => ?_⟩
  have hY0' : Y₀ ≤ Y := (le_max_left _ _).trans hY
  have hYe : Real.exp 2 ≤ Y := (le_max_right _ _).trans hY
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 2) hYe
  have hL2 : 2 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 2) hYe
    rwa [Real.log_exp] at this
  have hz0 : 0 ≤ Y ^ (ε / 5) := Real.rpow_nonneg hY0.le _
  obtain ⟨d, hF, hd16, hqd, hlo, hhi, hgood, hwin⟩ := h Y hY0' q hq8 hqlo hqhi
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hF.out.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hFq.out.pos
  have hdlo : Y ^ (ε / 5) * Real.log Y ^ 2 / 2 < Real.log d := by
    have h1 : Real.log (Real.exp (Y ^ (ε / 5) * Real.log Y ^ 2) ^ (1 / 2 : ℝ)) < Real.log d :=
      Real.log_lt_log (Real.rpow_pos_of_pos (Real.exp_pos _) _) hlo
    rw [Real.log_rpow (Real.exp_pos _), Real.log_exp] at h1
    linarith
  have hqd' : q < d := by
    have h1 : Real.log q < Real.log d := by
      have h2 : a * Y ^ (ε / 5) ≤ Y ^ (ε / 5) := by nlinarith
      have hLL : 4 ≤ Real.log Y ^ 2 := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left hLL hz0
      have h3 : Y ^ (ε / 5) ≤ Y ^ (ε / 5) * Real.log Y ^ 2 / 2 := by linarith
      linarith
    have : (q : ℝ) < d := (Real.log_lt_log_iff hq0 hd0).1 h1
    exact_mod_cast this
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hq8
    norm_num at hq8
  have hd2 : d ≠ 2 := by
    intro h
    rw [h] at hd16
    norm_num at hd16
  refine ⟨d, hF, hd16, hqd, hdlo, ?_, ?_, ?_⟩
  · have h1 := Real.log_le_log hd0 hhi
    rwa [Real.log_exp] at h1
  · intro y hy
    rw [Geta_chiNeg_eq, Geta_chiNegProd_eq]
    exact hwin y hy
  · intro N _ χ hp hr hj hdN β hβ1 _
    obtain ⟨j, hj⟩ := hj
    obtain ⟨t, rfl⟩ : ∃ t, N = t * d := by
      obtain ⟨t, ht⟩ := hdN
      exact ⟨t, by rw [ht, mul_comm]⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact (NeZero.ne (0 * d)) (zero_mul d)
    haveI : NeZero t := ⟨ht0⟩
    have htj : t ∣ 2 ^ j * q := by
      rw [← mul_assoc] at hj
      exact Nat.dvd_of_mul_dvd_mul_right hF.out.pos hj
    have hcop2 : Nat.Coprime (2 ^ j) d :=
      Nat.Coprime.pow_left j ((Nat.coprime_primes Nat.prime_two hF.out).2 (Ne.symm hd2))
    have hcopq : Nat.Coprime q d := (Nat.coprime_primes hFq.out hF.out).2 hqd'.ne
    have hcop : Nat.Coprime t d := (Nat.Coprime.mul_left hcop2 hcopq).coprime_dvd_left htj
    obtain ⟨θ, hθp, hθ2, rfl⟩ := factor_tw (by omega) hcop χ hp hr
    have hg : GoodFor (8 * Real.exp (a * Y ^ (ε / 5)) *
        Real.exp (Y ^ (ε / 5) * Real.log Y ^ 2)) (tw θ d) := by
      by_cases hqt : q ∣ t
      · obtain ⟨s, rfl⟩ : ∃ s, t = s * q := by
          obtain ⟨s, hs⟩ := hqt
          exact ⟨s, by rw [hs, mul_comm]⟩
        have hs0 : s ≠ 0 := by
          rintro rfl
          exact ht0 (zero_mul q)
        haveI : NeZero s := ⟨hs0⟩
        have hsj : s ∣ 2 ^ j := Nat.dvd_of_mul_dvd_mul_right hFq.out.pos htj
        have hcs : Nat.Coprime s q := by
          have : Nat.Coprime (2 ^ j) q :=
            Nat.Coprime.pow_left j ((Nat.coprime_primes Nat.prime_two hFq.out).2 (Ne.symm hq2))
          exact this.coprime_dvd_left hsj
        obtain ⟨θ', hθ'p, hθ'2, _⟩ := factor_tw (by omega) hcs θ hθp (real_of_sq_eq_one hθ2)
        have hs8 : s ≤ 8 := real_prim_two_pow_le_eight θ' hθ'p (real_of_sq_eq_one hθ'2) j hsj
        exact hgood (s * q) θ (Or.inr ⟨s, dvd_eight_of_two_pow hsj hs8, rfl⟩) hθp hθ2
      · have hcq : Nat.Coprime t q :=
          (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hFq.out).2 hqt))
        have htj' : t ∣ 2 ^ j := hcq.dvd_of_dvd_mul_right htj
        have ht8 : t ≤ 8 := real_prim_two_pow_le_eight θ hθp (real_of_sq_eq_one hθ2) j htj'
        exact hgood t θ (Or.inl (dvd_eight_of_two_pow htj' ht8)) hθp hθ2
    refine hg.2.2.2 (β : ℂ) (by simpa using hβ1) ?_
    simp only [Complex.ofReal_im, abs_zero]
    positivity

end JustRH
