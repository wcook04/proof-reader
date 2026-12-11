import Mathlib
import JustRHLean.StageCommon
import JustRHLean.Upstream.Formalism.GL3MeanSquares.GenusMeanAsymptotics.JacobiCharacterSums.CountOut
import JustRHLean.Upstream.Formalism.GL3MeanSquares.GenusMeanAsymptotics.JacobiCharacterSums.TailFinal
import JustRHLean.Upstream.Formalism.GL3MeanSquares.GenusMeanAsymptotics.JacobiCharacterSums.MSqFinal
import JustRHLean.Upstream.Formalism.GL3MeanSquares.GenusMeanAsymptotics.JacobiCharacterSums.PNTFinal

/-!
# Stage 2 (long manuscript, Theorem 5.12) for the family `d ≡ 8q - 1 (mod 16 q)`

`stage2_family`: fix `0 < ε ≤ 1/4`, `J > 1` and `0 < a ≤ 1` with `a J² ≤ 2`. For every large `Y`
and every prime `q ≡ 3 (mod 8)` with `a Y^{ε/5}/2 < log q ≤ a Y^{ε/5}` there is one prime `d` with
`d ≡ 7 (mod 16)`, `q ∣ d + 1`, `X₂^{1/2} < d ≤ X₂`, `X₂ = exp(Y^{ε/5} log² Y)`, such that

* every twist `tw θ d` of a real primitive `θ` modulo `t`, `t ∣ 8` or `t = s q` with `s ∣ 8`, is
  `GoodFor (8 exp(a Y^{ε/5}) X₂)`, and
* `‖G_χ(y)‖ ≤ y^{1/2+ε}` for every `y ∈ [Y, Y^J]`, for `χ = tw one1 d` and `χ = tw (tw one1 q) d`.

Quantifiers: `ε`, `J`, `a` fixed; then `Y`; then `q`; then `d` for that `q`. The same `d` serves
every `y` in the window, and the threshold for `Y` does not depend on `q`.

The family is `PPset (16 q) (8 q - 1) X₂`. The upstream theorems are applied at the anchor
`x = Y^J` with `ε₁ = ε/J`. Their hypothesis `(1/4) log² x · log m₀ ≤ log X₂` with `m₀ = 16 q` is the
reason for the condition `a J² ≤ 2`: it needs `log q` of size at most `2 Y^{ε/5}/J²`.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

noncomputable section

namespace JustRH

open Finset Classical Filter
open Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds
open Formalism.HermitianLattices.ZeroFreeRegionGL2

theorem stage2_family (ε J a : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (hJ : 1 < J) (ha : 0 < a)
    (ha1 : a ≤ 1) (haJ : a * J ^ 2 ≤ 2) :
    ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, ∀ (q : ℕ) [Fact q.Prime], q % 8 = 3 →
      a * Y ^ (ε / 5) / 2 < Real.log q → Real.log q ≤ a * Y ^ (ε / 5) →
      ∃ (d : ℕ) (_ : Fact d.Prime), d % 16 = 7 ∧ q ∣ d + 1 ∧
        Real.exp (Y ^ (ε / 5) * Real.log Y ^ 2) ^ (1 / 2 : ℝ) < (d : ℝ) ∧
        (d : ℝ) ≤ Real.exp (Y ^ (ε / 5) * Real.log Y ^ 2) ∧
        (∀ (t : ℕ) [NeZero t] (θ : DirichletCharacter ℂ t),
          (t ∣ 8 ∨ ∃ s : ℕ, s ∣ 8 ∧ t = s * q) → θ.IsPrimitive → θ ^ 2 = 1 →
          GoodFor (8 * Real.exp (a * Y ^ (ε / 5)) * Real.exp (Y ^ (ε / 5) * Real.log Y ^ 2))
            (tw θ d)) ∧
        ∀ y ∈ Set.Icc Y (Y ^ J), ‖Gchi (tw one1 d) y‖ ≤ y ^ (1 / 2 + ε) ∧
          ‖Gchi (tw (tw one1 q) d) y‖ ≤ y ^ (1 / 2 + ε) := by
  have hJ0 : 0 < J := by linarith
  have hJne : J ≠ 0 := hJ0.ne'
  set ε₁ := ε / J with hε₁def
  have hε₁ : 0 < ε₁ := div_pos hε hJ0
  have hε₁1 : ε₁ ≤ 1 := by
    rw [hε₁def, div_le_one hJ0]; linarith
  have hP := Formalism.HermitianLattices.Ext.PrimesInProgressions.pnt_progressions_relative_weak_holds
  obtain ⟨Cms, xms, hCms, hMS⟩ := mean_square_of_pnt_progressions hP ε₁ hε₁ hε₁1
  obtain ⟨Ct, xt, hBT⟩ := Formalism.HermitianLattices.Ext.BoxTail.box_tail_bound ε₁ hε₁ hε₁1
  obtain ⟨Cb, hBC⟩ := Formalism.HermitianLattices.Ext.PrimitiveCharacterCasts.boxCountHyp_outright
  obtain ⟨xtw, hTW⟩ := twist_bound hP Formalism.ZeroFreeDirichlet.zFRDirichlet
    Formalism.ZeroFreeDirichlet.excBound ε₁ hε₁
  obtain ⟨Cθ, xθ, hCθ, hTH⟩ := theta_meansq
  set K : ℝ := (Fintype.card (DirichletCharacter ℂ 1) : ℝ) + Fintype.card (DirichletCharacter ℂ 2)
    + Fintype.card (DirichletCharacter ℂ 4) + Fintype.card (DirichletCharacter ℂ 8) with hK
  have hK0 : 0 ≤ K := by positivity
  have ev := (eventually_ge_atTop (max 64 (max (max xms xt) (max xtw (xθ + 2))))).and
    ((Real.tendsto_log_atTop.eventually_ge_atTop 3).and
    ((ev_rpow_ge (J ^ 2 * Real.log 16 / 2) (ε / 5) (by positivity)).and
    ((ev_log_pow_le (800 * J / a) (ε / 5) (by positivity) 1).and
    ((ev_rpow_ge (max 7 (4 * J)) (ε / 5) (by positivity)).and
    ((ev_log_pow_le 3 (ε / 20) (by positivity) 2).and
    ((ev_log_pow_le (512 * Cms * J) (2 * ε) (by positivity) 1).and
    ((ev_log_pow_le (2048 * Cθ * J ^ 2) (2 * ε) (by positivity) 2).and
    (ev_rpow_ge (16 * (K + 15) * |Cb|) (ε / 5) (by positivity)))))))))
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨Y₀, fun Y hY q hFq hq8 hqlo hqhi => ?_⟩
  obtain ⟨c1, cL, c2, c3, c4, c5, c7, c8, c10⟩ := hY₀ Y hY
  simp only [max_le_iff] at c1 c4
  obtain ⟨hY64, ⟨hYms, hYt⟩, hYtw, hYθ⟩ := c1
  obtain ⟨hz7, hz4J⟩ := c4
  have hY0 : 0 < Y := by linarith only [hY64]
  have hY1 : 1 ≤ Y := by linarith only [hY64]
  set L := Real.log Y with hLdef
  have hL3 : 3 ≤ L := cL
  have hL1 : 1 ≤ L := by linarith only [hL3]
  have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL3]
  have hL26 : 6 ≤ L ^ 2 := by nlinarith only [hL3]
  set x := Y ^ J with hxdef
  have hYx : Y ≤ x := Real.self_le_rpow_of_one_le hY1 hJ.le
  have hx0 : 0 < x := by linarith only [hYx, hY0]
  have hx1 : 1 ≤ x := by linarith only [hYx, hY1]
  have hlogx : Real.log x = J * L := Real.log_rpow hY0 J
  set Lx := Real.log x with hLxdef
  have hLx1 : 1 ≤ Lx := by rw [hlogx]; nlinarith only [hJ, hL1]
  set z := Y ^ (ε / 5) with hzdef
  have hz0 : 0 ≤ z := by linarith only [hz7]
  have haz0 : 0 ≤ a * z := mul_nonneg ha.le hz0
  have haz : a * z ≤ z := by nlinarith only [ha1, hz0]
  set Xq := Real.exp (a * z) with hXqdef
  have hXq1 : 1 ≤ Xq := Real.one_le_exp haz0
  set X := Real.exp (z * L ^ 2) with hXdef
  have hX0 : 0 < X := Real.exp_pos _
  have hzL0 : 0 ≤ z * L ^ 2 := by positivity
  have hX1' : 1 ≤ X := Real.one_le_exp hzL0
  have hlogX : Real.log X = z * L ^ 2 := Real.log_exp _
  have hxz5 : x ^ (ε₁ / 5) = z := rpow_anchor_div hY0.le hJne ε 5
  have hxz6 : x ^ (ε₁ / 6) = Y ^ (ε / 6) := rpow_anchor_div hY0.le hJne ε 6
  have hxz4 : x ^ (ε₁ / 4) = Y ^ (ε / 4) := rpow_anchor_div hY0.le hJne ε 4
  have hxε : x ^ ε₁ = Y ^ ε := rpow_anchor hY0.le hJne ε
  have hY6z : Y ^ (ε / 6) ≤ z := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith only [hε])
  -- the prime q
  have hqp : q.Prime := hFq.out
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hq8
    norm_num at hq8
  have hqXq : (q : ℝ) ≤ Xq := by
    rw [hXqdef, ← Real.exp_log hq0]
    exact Real.exp_le_exp.mpr hqhi
  have hx400 : x ^ 400 < (q : ℝ) := by
    have e : Real.exp (J * L) = x := by rw [← hlogx]; exact Real.exp_log hx0
    have h1 : x ^ 400 = Real.exp (400 * (J * L)) := by
      rw [← e, ← Real.exp_nat_mul]; norm_num
    rw [h1, ← Real.exp_log hq0]
    apply Real.exp_lt_exp.mpr
    have h := c3
    rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ ha] at h
    linarith only [h, hqlo]
  set m₀ := 16 * q with hm₀
  set a₀ := 8 * q - 1 with ha₀
  have h8 : 8 ∣ m₀ := ⟨2 * q, by rw [hm₀]; ring⟩
  have hcop : Nat.Coprime a₀ m₀ := by
    have hodd : Nat.Coprime a₀ 2 := by
      rw [Nat.coprime_comm, Nat.coprime_two_left, Nat.odd_iff, ha₀]
      have := hqp.pos
      omega
    have h16 : Nat.Coprime a₀ 16 := by
      have := Nat.Coprime.pow_right 4 hodd
      simpa using this
    have hq' : Nat.Coprime a₀ q := by
      have hg := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right a₀ q) 8)
        (Nat.gcd_dvd_left a₀ q)
      have h1 : 8 * q - a₀ = 1 := by
        rw [ha₀]
        have := hqp.pos
        omega
      rw [h1] at hg
      exact Nat.dvd_one.mp hg
    exact Nat.Coprime.mul_right h16 hq'
  have ha4 : a₀ % 4 = 3 := by
    rw [ha₀]
    have := hqp.pos
    omega
  -- upstream size hypotheses at the anchor
  have hlogm : Real.log ((m₀ : ℕ) : ℝ) ≤ Real.log 16 + a * z := by
    rw [hm₀]
    push_cast
    rw [Real.log_mul (by norm_num) hq0.ne']
    linarith only [hqhi]
  have hlogm0 : 0 ≤ Real.log ((m₀ : ℕ) : ℝ) :=
    Real.log_nonneg (by
      have : 1 ≤ m₀ := by rw [hm₀]; have := hqp.pos; omega
      exact_mod_cast this)
  have hX1 : (1 / 4) * Real.log x ^ 2 * Real.log ((m₀ : ℕ) : ℝ) ≤ Real.log X := by
    rw [hlogX, show Real.log x = J * L from hlogx]
    have h1 : (1 / 4) * J ^ 2 * (Real.log 16 + a * z) ≤ z := by
      have h := c2
      nlinarith only [h, haJ, hz0]
    have h2 : (1 / 4 : ℝ) * (J * L) ^ 2 * Real.log ((m₀ : ℕ) : ℝ) ≤
        (1 / 4) * (J * L) ^ 2 * (Real.log 16 + a * z) :=
      mul_le_mul_of_nonneg_left hlogm (by positivity)
    have h3 : (1 / 4 : ℝ) * (J * L) ^ 2 * (Real.log 16 + a * z) =
        ((1 / 4) * J ^ 2 * (Real.log 16 + a * z)) * L ^ 2 := by ring
    have h4 : ((1 / 4) * J ^ 2 * (Real.log 16 + a * z)) * L ^ 2 ≤ z * L ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith only [h2, h3, h4]
  have hX2 : x ^ (ε₁ / 6) ≤ Real.log X := by
    rw [hxz6, hlogX]
    nlinarith only [hY6z, hL2, hz0]
  have hX3 : Real.log X ≤ x ^ (ε₁ / 5) * Real.log x ^ 2 := by
    rw [hxz5, hlogX, show Real.log x = J * L from hlogx]
    have h1 : L ^ 2 ≤ (J * L) ^ 2 := by
      rw [mul_pow]
      have hJ2 : 1 ≤ J ^ 2 := by nlinarith only [hJ]
      exact le_mul_of_one_le_left (by positivity) hJ2
    exact mul_le_mul_of_nonneg_left h1 hz0
  have hsm : ∀ p : ℕ, p.Prime → p ∣ m₀ → (p : ℝ) ≤ x ^ (ε₁ / 5) ∨ x ^ 400 < (p : ℝ) := by
    intro p hp hpm
    rw [hm₀] at hpm
    rcases (Nat.Prime.dvd_mul hp).1 hpm with h | h
    · left
      have h2 : p = 2 := by
        have : p ∣ 2 ^ 4 := by simpa using h
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)
      rw [hxz5, h2]; push_cast; linarith only [hz7]
    · right
      rw [(Nat.prime_dvd_prime_iff_eq hp hqp).mp h]
      exact hx400
  have hxms : xms ≤ x := hYms.trans hYx
  have hxt : xt ≤ x := hYt.trans hYx
  have hxtw : xtw ≤ x := hYtw.trans hYx
  set PP := PPset m₀ a₀ X with hPPdef
  set θ₂ := tw one1 q with hθ₂
  obtain ⟨hcount, hmsq1⟩ := hMS x X m₀ a₀ (fun n => one1 (n : ZMod 1)) hxms h8 hsm hcop
    ha4 hX1 hX2 hX3 (fun n => DirichletCharacter.norm_le_one one1 _)
    (fun a b => by push_cast; exact map_mul _ _ _)
  obtain ⟨-, hmsq2⟩ := hMS x X m₀ a₀ (fun n => θ₂ (n : ZMod (1 * q))) hxms h8 hsm hcop
    ha4 hX1 hX2 hX3 (fun n => DirichletCharacter.norm_le_one θ₂ _)
    (fun a b => by push_cast; exact map_mul _ _ _)
  have hm₀pos : 0 < m₀ := by rw [hm₀]; have := hqp.pos; omega
  obtain ⟨ns0, htw0⟩ := hTW x X m₀ a₀ hxtw hm₀pos h8 hcop hX1 hX2 hX3
  have hPc : (0 : ℝ) ≤ (PP.card : ℝ) := Nat.cast_nonneg _
  have hqodd : q % 2 = 1 := by omega
  have hmem : ∀ d ∈ PP, d.Prime ∧ d % 16 = 7 ∧ q ∣ d + 1 ∧ X ^ (1 / 2 : ℝ) < (d : ℝ) ∧
      (d : ℝ) ≤ X := by
    intro d hd
    obtain ⟨h1, h2, h3, h4⟩ := mem_PPset hX0.le hd
    obtain ⟨h5, h6⟩ := mem_PPset_mod hqp.pos hqodd h2
    exact ⟨h1, h5, h6, h3, h4⟩
  have hsqrtX : x ^ 2 ≤ X ^ (1 / 2 : ℝ) := by
    rw [hXdef, ← Real.exp_mul]
    have h1 : x ^ 2 = Real.exp (2 * (J * L)) := by
      have e : Real.exp (J * L) = x := by rw [← hlogx]; exact Real.exp_log hx0
      rw [← e, ← Real.exp_nat_mul]; norm_num
    rw [h1]
    apply Real.exp_le_exp.mpr
    have h2 : 4 * J * L ≤ z * L := mul_le_mul_of_nonneg_right hz4J (by linarith only [hL1])
    have hLL : L ≤ L ^ 2 := by nlinarith only [hL1]
    have h3 : z * L ≤ z * L ^ 2 := mul_le_mul_of_nonneg_left hLL hz0
    linarith only [h2, h3]
  have hXqX : Xq ≤ X ^ (1 / 2 : ℝ) := by
    rw [hXdef, hXqdef, ← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    nlinarith only [haz, hz0, hL26]
  -- thresholds
  set TA := x ^ (1 / 2 + ε) / 8 with hTAdef
  have hTA0 : 0 < TA := by positivity
  have hxpow : x ^ (1 / 2 + ε) * x ^ (1 / 2 + ε) = x * x ^ (2 * ε) := by
    rw [← Real.rpow_add hx0]
    have : (1 / 2 + ε + (1 / 2 + ε) : ℝ) = 1 + 2 * ε := by ring
    rw [this, Real.rpow_add hx0, Real.rpow_one]
  have hY2ε : Y ^ (2 * ε) ≤ x ^ (2 * ε) := Real.rpow_le_rpow hY0.le hYx (by positivity)
  have hTA2 : 8 * (Cms * x * Lx) ≤ TA ^ 2 := by
    have e : TA ^ 2 = x * x ^ (2 * ε) / 64 := by
      rw [hTAdef, div_pow, sq, hxpow]; norm_num
    rw [e]
    have h7 : 512 * Cms * J * L ^ 1 ≤ Y ^ (2 * ε) := c7
    rw [pow_one] at h7
    have h7' : 512 * Cms * Lx ≤ x ^ (2 * ε) := by
      rw [hlogx]; linarith only [h7, hY2ε]
    have : 8 * (Cms * x * Lx) = x * (512 * Cms * Lx) / 64 := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h7' hx0.le) (by norm_num)
  set A₁ := PP.filter fun d => TA < SSn one1 x d with hA₁def
  set A₂ := PP.filter fun d => TA < SSn θ₂ x d with hA₂def
  have hA₁ : (A₁.card : ℝ) ≤ PP.card / 8 :=
    (anchor_count one1 PP hTA0 hmsq1).trans (eighth_of_le (pow_pos hTA0 2) hPc hTA2)
  have hA₂ : (A₂.card : ℝ) ≤ PP.card / 8 :=
    (anchor_count θ₂ PP hTA0 hmsq2).trans (eighth_of_le (pow_pos hTA0 2) hPc hTA2)
  set TB := Y ^ (2 * ε) / 64 with hTBdef
  have hTB0 : 0 < TB := by positivity
  have hη0 : (0 : ℝ) ≤ x ^ (-3 : ℝ) := Real.rpow_nonneg hx0.le _
  have hfloorx : x ≤ (⌊x ^ 400⌋₊ : ℝ) := by
    have h1 : x ^ 400 - 1 < (⌊x ^ 400⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hx2 : (2 : ℝ) ≤ x := by linarith only [hYx, hY64]
    have h2 : x ^ 2 ≤ x ^ 400 := pow_le_pow_right₀ hx1 (by norm_num)
    nlinarith only [h1, hx2, h2]
  have hY2 : (2 : ℝ) ≤ Y := by linarith only [hY64]
  have hz1 : (1 : ℝ) ≤ z := by linarith only [hz7]
  -- size of the mean of W
  have hVB : 8 * (Cθ * (Lx * (1 + Lx) + z ^ 2 * Lx ^ 2 * (2 / (⌊Y⌋₊ : ℝ))
      + x ^ (-3 : ℝ) * Lx ^ 2 * x)) ≤ TB := by
    have hfl : Y / 2 ≤ (⌊Y⌋₊ : ℝ) := by
      have := Nat.sub_one_lt_floor Y
      linarith only [this, hY64]
    have hfl0 : (0 : ℝ) < (⌊Y⌋₊ : ℝ) := by linarith only [hfl, hY0]
    have hz2 : z ^ 2 ≤ Y / 4 := by
      have h1 : z ^ 2 = Y ^ (2 * ε / 5) := by
        rw [hzdef, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; congr 1; push_cast; ring
      have h2 : Y ^ (2 * ε / 5) ≤ Y ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY1 (by linarith only [hε1])
      have h3 : Y ^ (1 / 2 : ℝ) = Real.sqrt Y := (Real.sqrt_eq_rpow Y).symm
      have h4 : (8 : ℝ) ≤ Real.sqrt Y := by
        rw [show (8 : ℝ) = Real.sqrt 64 by
          rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hY64
      have h5 : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY0.le
      rw [h1]
      nlinarith only [h2, h3, h4, h5]
    have t2 : z ^ 2 * Lx ^ 2 * (2 / (⌊Y⌋₊ : ℝ)) ≤ Lx ^ 2 := by
      have h1 : 2 / (⌊Y⌋₊ : ℝ) ≤ 4 / Y := by
        rw [div_le_div_iff₀ hfl0 hY0]; linarith only [hfl]
      have h2 : z ^ 2 * (4 / Y) ≤ 1 := by
        rw [mul_div_assoc', div_le_one hY0]; linarith only [hz2]
      have hLL : 0 ≤ Lx ^ 2 := sq_nonneg _
      calc z ^ 2 * Lx ^ 2 * (2 / (⌊Y⌋₊ : ℝ)) ≤ z ^ 2 * Lx ^ 2 * (4 / Y) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (z ^ 2 * (4 / Y)) * Lx ^ 2 := by ring
        _ ≤ 1 * Lx ^ 2 := mul_le_mul_of_nonneg_right h2 hLL
        _ = Lx ^ 2 := one_mul _
    have t3 : x ^ (-3 : ℝ) * Lx ^ 2 * x ≤ Lx ^ 2 := by
      have h1 : x ^ (-3 : ℝ) ≤ x ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have h2 : x ^ (-1 : ℝ) * x = 1 := by
        rw [Real.rpow_neg_one, inv_mul_cancel₀ hx0.ne']
      have hLL : 0 ≤ Lx ^ 2 := sq_nonneg _
      calc x ^ (-3 : ℝ) * Lx ^ 2 * x = (x ^ (-3 : ℝ) * x) * Lx ^ 2 := by ring
        _ ≤ (x ^ (-1 : ℝ) * x) * Lx ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hx0.le) hLL
        _ = Lx ^ 2 := by rw [h2, one_mul]
    have t1 : Lx * (1 + Lx) ≤ 2 * Lx ^ 2 := by nlinarith only [hLx1]
    have h8' : 2048 * Cθ * J ^ 2 * L ^ 2 ≤ Y ^ (2 * ε) := c8
    have h8'' : 2048 * Cθ * Lx ^ 2 ≤ Y ^ (2 * ε) := by
      rw [hlogx]; linarith only [h8']
    have hsum : Lx * (1 + Lx) + z ^ 2 * Lx ^ 2 * (2 / (⌊Y⌋₊ : ℝ)) + x ^ (-3 : ℝ) * Lx ^ 2 * x
        ≤ 4 * Lx ^ 2 := by linarith only [t1, t2, t3]
    have := mul_le_mul_of_nonneg_left hsum hCθ.le
    rw [hTBdef]
    linarith only [this, h8'']
  have hwc : ∀ {t : ℕ} (θ : DirichletCharacter ℂ t),
      ((PP.filter fun d => TB < Wq θ Y x d).card : ℝ) ≤ PP.card / 8 := by
    intro t θ
    have h := window_count (C := Cθ) (x₀ := xθ) hTH hCθ.le θ PP m₀ a₀ ns0 (Y := Y) (X := x)
      (y := z) (η := x ^ (-3 : ℝ)) (T := TB) hYθ hY2 hYx h8 hcop hz1
      (by
        intro p hp hpm
        rcases hsm p hp hpm with h | h
        · left; rw [← hxz5]; exact h
        · right; exact h)
      (by
        intro d hd
        obtain ⟨h1, h2, h3, _⟩ := mem_PPset hX0.le hd
        exact ⟨h1, h2, lt_of_le_of_lt hsqrtX h3⟩)
      hη0
      (by
        intro s hs1 hs2 hs3 hs4 hs5 hs6
        refine htw0 s hs1 hs2 hs3 hs4 ?_ hs6
        have : (s : ℝ) ≤ ((⌊x ^ 400⌋₊ ^ 2 : ℕ) : ℝ) := by
          push_cast
          nlinarith only [hs5, hfloorx, hx1]
        exact_mod_cast this)
      hTB0
    exact h.trans (eighth_of_le hTB0 hPc hVB)
  set B₁ := PP.filter fun d => TB < Wq one1 Y x d with hB₁def
  set B₂ := PP.filter fun d => TB < Wq θ₂ Y x d with hB₂def
  have hB₁ : (B₁.card : ℝ) ≤ PP.card / 8 := hwc one1
  have hB₂ : (B₂.card : ℝ) ≤ PP.card / 8 := hwc θ₂
  -- the box exceptions
  set Q := 8 * Xq * X with hQdef
  have hdq : ∀ d ∈ PP, q < d := by
    intro d hd
    obtain ⟨_, _, _, h3, _⟩ := hmem d hd
    have : (q : ℝ) < d := lt_of_le_of_lt (hqXq.trans hXqX) h3
    exact_mod_cast this
  have hbox8 : ∀ (t : ℕ) [NeZero t], t ∣ 8 →
      ∀ d ∈ PP, d % 4 = 3 ∧ d.Coprime t ∧ ((t * d : ℕ) : ℝ) ≤ Q := by
    intro t _ ht d hd
    obtain ⟨h1, h2, _, _, h4⟩ := hmem d hd
    refine ⟨by omega, ?_, ?_⟩
    · have hd2 : Nat.Coprime d 2 := by
        rw [Nat.coprime_comm, Nat.coprime_two_left]
        exact Nat.odd_iff.mpr (by omega)
      have : Nat.Coprime d 8 := by
        have := Nat.Coprime.pow_right 3 hd2
        simpa using this
      exact this.coprime_dvd_right ht
    · have ht8 : (t : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_dvd (by norm_num) ht
      push_cast
      rw [hQdef]
      have h5 : (t : ℝ) * d ≤ 8 * X := mul_le_mul ht8 h4 (Nat.cast_nonneg _) (by norm_num)
      have h6 : 8 * X ≤ 8 * Xq * X := by nlinarith only [hXq1, hX0]
      linarith only [h5, h6]
  have hboxq : ∀ (s : ℕ) [NeZero s], s ∣ 8 →
      ∀ d ∈ PP, d % 4 = 3 ∧ d.Coprime (s * q) ∧ ((s * q * d : ℕ) : ℝ) ≤ Q := by
    intro s _ hs d hd
    obtain ⟨h1, h2, _, _, h4⟩ := hmem d hd
    obtain ⟨_, hc8, _⟩ := hbox8 s hs d hd
    refine ⟨by omega, ?_, ?_⟩
    · exact Nat.Coprime.mul_right hc8 ((Nat.coprime_primes h1 hqp).2 (hdq d hd).ne')
    · have hs8 : (s : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_dvd (by norm_num) hs
      push_cast
      rw [hQdef]
      have h5 : (s : ℝ) * q ≤ 8 * Xq := mul_le_mul hs8 hqXq (Nat.cast_nonneg _) (by norm_num)
      exact mul_le_mul h5 h4 (Nat.cast_nonneg _) (by positivity)
  set Bad := badAll 1 Q PP ∪ badAll 2 Q PP ∪ badAll 4 Q PP ∪ badAll 8 Q PP
    ∪ badAll (1 * q) Q PP ∪ badAll (2 * q) Q PP ∪ badAll (4 * q) Q PP ∪ badAll (8 * q) Q PP
    with hBaddef
  have hbc0 := boxConst_nonneg hBC Q
  set cQ := Cb * Q ^ (1 / 4 : ℝ) with hcQ
  have hBad : (Bad.card : ℝ) ≤ (K + 15 * q) * cQ := by
    have h1 := badAll_card hBC 1 Q PP (hbox8 1 (by norm_num))
    have h2 := badAll_card hBC 2 Q PP (hbox8 2 (by norm_num))
    have h4 := badAll_card hBC 4 Q PP (hbox8 4 (by norm_num))
    have h8' := badAll_card hBC 8 Q PP (hbox8 8 (by norm_num))
    have g1 := (badAll_card hBC (1 * q) Q PP (hboxq 1 (by norm_num))).trans
      (mul_le_mul_of_nonneg_right (card_dc_le (1 * q)) hbc0)
    have g2 := (badAll_card hBC (2 * q) Q PP (hboxq 2 (by norm_num))).trans
      (mul_le_mul_of_nonneg_right (card_dc_le (2 * q)) hbc0)
    have g4 := (badAll_card hBC (4 * q) Q PP (hboxq 4 (by norm_num))).trans
      (mul_le_mul_of_nonneg_right (card_dc_le (4 * q)) hbc0)
    have g8 := (badAll_card hBC (8 * q) Q PP (hboxq 8 (by norm_num))).trans
      (mul_le_mul_of_nonneg_right (card_dc_le (8 * q)) hbc0)
    push_cast at g1 g2 g4 g8
    have hu : (Bad.card : ℝ) ≤ ((badAll 1 Q PP).card : ℝ) + (badAll 2 Q PP).card
        + (badAll 4 Q PP).card + (badAll 8 Q PP).card + (badAll (1 * q) Q PP).card
        + (badAll (2 * q) Q PP).card + (badAll (4 * q) Q PP).card
        + (badAll (8 * q) Q PP).card := by
      have a1 := Finset.card_union_le (badAll 1 Q PP ∪ badAll 2 Q PP ∪ badAll 4 Q PP
        ∪ badAll 8 Q PP ∪ badAll (1 * q) Q PP ∪ badAll (2 * q) Q PP ∪ badAll (4 * q) Q PP)
        (badAll (8 * q) Q PP)
      have a2 := Finset.card_union_le (badAll 1 Q PP ∪ badAll 2 Q PP ∪ badAll 4 Q PP
        ∪ badAll 8 Q PP ∪ badAll (1 * q) Q PP ∪ badAll (2 * q) Q PP) (badAll (4 * q) Q PP)
      have a3 := Finset.card_union_le (badAll 1 Q PP ∪ badAll 2 Q PP ∪ badAll 4 Q PP
        ∪ badAll 8 Q PP ∪ badAll (1 * q) Q PP) (badAll (2 * q) Q PP)
      have a4 := Finset.card_union_le (badAll 1 Q PP ∪ badAll 2 Q PP ∪ badAll 4 Q PP
        ∪ badAll 8 Q PP) (badAll (1 * q) Q PP)
      have a5 := Finset.card_union_le (badAll 1 Q PP ∪ badAll 2 Q PP ∪ badAll 4 Q PP)
        (badAll 8 Q PP)
      have a6 := Finset.card_union_le (badAll 1 Q PP ∪ badAll 2 Q PP) (badAll 4 Q PP)
      have a7 := Finset.card_union_le (badAll 1 Q PP) (badAll 2 Q PP)
      have : Bad.card ≤ (badAll 1 Q PP).card + (badAll 2 Q PP).card
          + (badAll 4 Q PP).card + (badAll 8 Q PP).card + (badAll (1 * q) Q PP).card
          + (badAll (2 * q) Q PP).card + (badAll (4 * q) Q PP).card
          + (badAll (8 * q) Q PP).card := by rw [hBaddef]; omega
      exact_mod_cast this
    rw [hK]
    have e : ((Fintype.card (DirichletCharacter ℂ 1) : ℝ) + Fintype.card (DirichletCharacter ℂ 2)
        + Fintype.card (DirichletCharacter ℂ 4) + Fintype.card (DirichletCharacter ℂ 8)
        + 15 * q) * cQ =
        (Fintype.card (DirichletCharacter ℂ 1) : ℝ) * cQ
        + (Fintype.card (DirichletCharacter ℂ 2) : ℝ) * cQ
        + (Fintype.card (DirichletCharacter ℂ 4) : ℝ) * cQ
        + (Fintype.card (DirichletCharacter ℂ 8) : ℝ) * cQ
        + 1 * (q : ℝ) * cQ + 2 * (q : ℝ) * cQ + 4 * (q : ℝ) * cQ + 8 * (q : ℝ) * cQ := by ring
    rw [e]
    linarith only [hu, h1, h2, h4, h8', g1, g2, g4, g8]
  have hBad' : (Bad.card : ℝ) < PP.card / 2 := by
    have hX4 : 0 < X ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hX0 _
    have hXq0 : 0 < Xq := by linarith only [hXq1]
    have hQ4 : Q ^ (1 / 4 : ℝ) ≤ 8 * Xq * X ^ (1 / 4 : ℝ) := by
      rw [hQdef, Real.mul_rpow (by positivity) hX0.le, Real.mul_rpow (by norm_num) hXq0.le]
      have h1 : (8 : ℝ) ^ (1 / 4 : ℝ) ≤ (8 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at h1
      have h2 : Xq ^ (1 / 4 : ℝ) ≤ Xq ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hXq1 (by norm_num)
      rw [Real.rpow_one] at h2
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h1 h2 (Real.rpow_nonneg hXq0.le _) (by norm_num)) hX4.le
    have hQn : 0 ≤ Q ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
    have hKq : K + 15 * (q : ℝ) ≤ (K + 15) * Xq := by nlinarith only [hqXq, hXq1, hK0]
    have hKq0 : 0 ≤ K + 15 * (q : ℝ) := by positivity
    have h1 : (K + 15 * (q : ℝ)) * cQ ≤ (K + 15) * Xq * (|Cb| * (8 * Xq * X ^ (1 / 4 : ℝ))) := by
      have hc : cQ ≤ |Cb| * (8 * Xq * X ^ (1 / 4 : ℝ)) := by
        rw [hcQ]
        exact mul_le_mul (le_abs_self _) hQ4 hQn (abs_nonneg _)
      exact mul_le_mul hKq hc hbc0 (by positivity)
    have hexpz : 16 * (K + 15) * |Cb| < Real.exp z := by
      have := Real.add_one_le_exp z
      linarith only [this, c10]
    have hXhalf : Real.exp z * (Xq * Xq) ≤ X ^ (1 / 2 : ℝ) := by
      rw [hXdef, hXqdef, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [haz, hz0, hL26]
    have hX910 : X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) ≤ X ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_add hX0]
      exact Real.rpow_le_rpow_of_exponent_le hX1' (by norm_num)
    have hXqq : 0 < Xq * Xq := mul_pos hXq0 hXq0
    have h2 : (K + 15) * Xq * (|Cb| * (8 * Xq * X ^ (1 / 4 : ℝ))) <
        X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) / 2 := by
      have h3 := mul_lt_mul_of_pos_right hexpz hXqq
      have h4 : 16 * (K + 15) * |Cb| * (Xq * Xq) < X ^ (1 / 2 : ℝ) := lt_of_lt_of_le h3 hXhalf
      have h5 := mul_lt_mul_of_pos_left h4 hX4
      have e : (K + 15) * Xq * (|Cb| * (8 * Xq * X ^ (1 / 4 : ℝ))) =
          X ^ (1 / 4 : ℝ) * (16 * (K + 15) * |Cb| * (Xq * Xq)) / 2 := by ring
      rw [e]
      exact div_lt_div_of_pos_right h5 (by norm_num)
    calc (Bad.card : ℝ) ≤ (K + 15 * q) * cQ := hBad
      _ ≤ (K + 15) * Xq * (|Cb| * (8 * Xq * X ^ (1 / 4 : ℝ))) := h1
      _ < X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) / 2 := h2
      _ ≤ X ^ (9 / 10 : ℝ) / 2 := div_le_div_of_nonneg_right hX910 (by norm_num)
      _ ≤ PP.card / 2 := div_le_div_of_nonneg_right hcount (by norm_num)
  -- choose d
  have hcard : (A₁ ∪ A₂ ∪ B₁ ∪ B₂ ∪ Bad).card < PP.card := by
    have a1 := Finset.card_union_le (A₁ ∪ A₂ ∪ B₁ ∪ B₂) Bad
    have a2 := Finset.card_union_le (A₁ ∪ A₂ ∪ B₁) B₂
    have a3 := Finset.card_union_le (A₁ ∪ A₂) B₁
    have a4 := Finset.card_union_le A₁ A₂
    have : ((A₁ ∪ A₂ ∪ B₁ ∪ B₂ ∪ Bad).card : ℝ) < PP.card := by
      have : ((A₁ ∪ A₂ ∪ B₁ ∪ B₂ ∪ Bad).card : ℝ) ≤
          (A₁.card : ℝ) + A₂.card + B₁.card + B₂.card + Bad.card := by
        exact_mod_cast a1.trans (by omega)
      linarith only [this, hA₁, hA₂, hB₁, hB₂, hBad']
    exact_mod_cast this
  obtain ⟨d, hdPP, hdU⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_union, not_or] at hdU
  obtain ⟨⟨⟨⟨hdA₁, hdA₂⟩, hdB₁⟩, hdB₂⟩, hdBad⟩ := hdU
  obtain ⟨hdp, hd16, hqd, hdlo, hdhi⟩ := hmem d hdPP
  haveI hF : Fact d.Prime := ⟨hdp⟩
  have hd2 : d ≠ 2 := by
    intro h
    rw [h] at hd16
    norm_num at hd16
  rw [hBaddef] at hdBad
  simp only [Finset.mem_union, not_or] at hdBad
  obtain ⟨⟨⟨⟨⟨⟨⟨b1, b2⟩, b4⟩, b8⟩, bq1⟩, bq2⟩, bq4⟩, bq8⟩ := hdBad
  have hdiv8 : ∀ t : ℕ, t ∣ 8 → t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 8 := by
    intro t ht
    have h1 : t ∈ Nat.divisors 8 := Nat.mem_divisors.mpr ⟨ht, by norm_num⟩
    have h2 : Nat.divisors 8 = {1, 2, 4, 8} := by decide
    rw [h2] at h1
    simpa using h1
  have hgood8 : ∀ (t : ℕ) [NeZero t] (θ : DirichletCharacter ℂ t), t ∣ 8 → θ.IsPrimitive →
      θ ^ 2 = 1 → GoodFor Q (tw θ d) ∧ tw θ d ≠ 1 := by
    intro t _ θ ht hθ1 hθ2
    obtain ⟨_, hc, hQ⟩ := hbox8 t ht d hdPP
    have hnb : d ∉ badAll t Q PP := by
      rcases hdiv8 t ht with rfl | rfl | rfl | rfl
      · exact b1
      · exact b2
      · exact b4
      · exact b8
    exact good_of_not_bad θ Q PP d hθ1 hθ2 hd2 hc hQ hdPP hnb
  have hgoodq : ∀ (s : ℕ) [NeZero s] (θ : DirichletCharacter ℂ (s * q)), s ∣ 8 → θ.IsPrimitive →
      θ ^ 2 = 1 → GoodFor Q (tw θ d) ∧ tw θ d ≠ 1 := by
    intro s _ θ hs hθ1 hθ2
    obtain ⟨_, hc, hQ⟩ := hboxq s hs d hdPP
    have hnb : d ∉ badAll (s * q) Q PP := by
      rcases hdiv8 s hs with rfl | rfl | rfl | rfl
      · exact bq1
      · exact bq2
      · exact bq4
      · exact bq8
    exact good_of_not_bad θ Q PP d hθ1 hθ2 hd2 hc hQ hdPP hnb
  refine ⟨d, hF, hd16, hqd, hdlo, hdhi, ?_, ?_⟩
  · intro t inst θ ht h1 h2
    rcases ht with ht | ⟨s, hs, rfl⟩
    · exact (hgood8 t θ ht h1 h2).1
    · haveI : NeZero s := ⟨by
        rintro rfl
        exact (NeZero.ne (0 * q)) (zero_mul q)⟩
      exact (hgoodq s θ hs h1 h2).1
  -- the windows
  have hT : TwPrimitive := Formalism.HermitianLattices.ThinSetIntegral.twist_is_primitive_character
  obtain ⟨hθ₂p, _, hθ₂sq⟩ := hT.2 1 one1 q DirichletCharacter.isPrimitive_one_level_one hq2
    (Nat.coprime_one_right q)
  have hg1 := hgood8 1 one1 (by norm_num) DirichletCharacter.isPrimitive_one_level_one (one_pow 2)
  have hg2 := hgoodq 1 θ₂ (by norm_num) hθ₂p (hθ₂sq (one_pow 2))
  have hSA₁ : SSn one1 x d ≤ TA := by
    by_contra h
    exact hdA₁ (Finset.mem_filter.mpr ⟨hdPP, not_le.mp h⟩)
  have hSA₂ : SSn θ₂ x d ≤ TA := by
    by_contra h
    exact hdA₂ (Finset.mem_filter.mpr ⟨hdPP, not_le.mp h⟩)
  have hWB₁ : Wq one1 Y x d ≤ TB := by
    by_contra h
    exact hdB₁ (Finset.mem_filter.mpr ⟨hdPP, not_le.mp h⟩)
  have hWB₂ : Wq θ₂ Y x d ≤ TB := by
    by_contra h
    exact hdB₂ (Finset.mem_filter.mpr ⟨hdPP, not_le.mp h⟩)
  have hlogQ : Real.log Q = Real.log 8 + a * z + z * L ^ 2 := by
    have hXq0 : 0 < Xq := by linarith only [hXq1]
    rw [hQdef, Real.log_mul (by positivity) hX0.ne', Real.log_mul (by norm_num) hXq0.ne', hlogX,
      hXqdef, Real.log_exp]
  have hw1 : x ^ (ε₁ / 6) ≤ Real.log Q := by
    rw [hxz6, hlogQ]
    have h8l : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    nlinarith only [h8l, hY6z, haz0, hL2, hz0]
  have hw2 : Real.log Q ≤ x ^ (ε₁ / 4) := by
    rw [hxz4, hlogQ]
    have h1 : Y ^ (ε / 4) = z * Y ^ (ε / 20) := by
      rw [hzdef, ← Real.rpow_add hY0]; congr 1; ring
    have h2 : 3 * L ^ 2 ≤ Y ^ (ε / 20) := c5
    have h3 := log_eight_le
    rw [h1]
    have h4 : z * (3 * L ^ 2) ≤ z * Y ^ (ε / 20) := mul_le_mul_of_nonneg_left h2 hz0
    nlinarith only [h3, h4, hz7, haz, hL2, hz0]
  have hlast : x ^ ε₁ ≤ x ^ (1 / 2 + ε) / 8 := by
    rw [hxε]
    have h1 : Y ^ (1 / 2 + ε) ≤ x ^ (1 / 2 + ε) := Real.rpow_le_rpow hY0.le hYx (by positivity)
    have h2 : Y ^ (1 / 2 + ε) = Y ^ (1 / 2 : ℝ) * Y ^ ε := Real.rpow_add hY0 _ _
    have h3 : Y ^ (1 / 2 : ℝ) = Real.sqrt Y := (Real.sqrt_eq_rpow Y).symm
    have h4 : (8 : ℝ) ≤ Real.sqrt Y := by
      rw [show (8 : ℝ) = Real.sqrt 64 by
        rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hY64
    have h5 : 0 < Y ^ ε := Real.rpow_pos_of_pos hY0 _
    rw [h2, h3] at h1
    have h6 : 8 * Y ^ ε ≤ Real.sqrt Y * Y ^ ε := mul_le_mul_of_nonneg_right h4 h5.le
    linarith only [h1, h6]
  have hεh : ε ≤ 1 / 2 := by linarith only [hε1]
  obtain ⟨hwin1, _⟩ := window_single hBT hxt hx1 hw1 hw2 hlast hY2 hε
    hεh one1 d hg1.1 hg1.2 hSA₁ hWB₁
  obtain ⟨hwin2, _⟩ := window_single hBT hxt hx1 hw1 hw2 hlast hY2 hε
    hεh θ₂ d hg2.1 hg2.2 hSA₂ hWB₂
  intro y hy
  have hy0 : 0 ≤ y ^ (1 / 2 + ε) := Real.rpow_nonneg (by linarith only [hy.1, hY0]) _
  have h1 := hwin1 y hy
  have h2 := hwin2 y hy
  exact ⟨by linarith only [h1, hy0], by linarith only [h2, hy0]⟩

end JustRH
