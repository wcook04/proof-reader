import Mathlib
import JustRHLean.StageCommon
import JustRHLean.Upstream.Formalism.GL3MeanSquares.GenusMeanAsymptotics.JacobiCharacterSums.CountOut
import JustRHLean.Upstream.Formalism.GL3MeanSquares.GenusMeanAsymptotics.JacobiCharacterSums.TailFinal
import JustRHLean.Upstream.Formalism.GL3MeanSquares.GenusMeanAsymptotics.JacobiCharacterSums.MSqFinal
import JustRHLean.Upstream.Formalism.GL3MeanSquares.GenusMeanAsymptotics.JacobiCharacterSums.PNTFinal

/-!
# Stage 1 (long manuscript, Theorem 5.10) for the family `q ≡ 3 (mod 8)`

`stage1_family`: for `0 < ε ≤ 1/4`, `J > 1`, `0 < a ≤ 1` and every large `Y` there is one prime `q ≡ 3 (mod 8)`
with `exp(a Y^{ε/5})^{1/2} < q ≤ exp(a Y^{ε/5})` such that

* every twist `tw θ q` of a real primitive `θ` modulo `t ∣ 8` is `GoodFor (8 exp(a Y^{ε/5}))`
  (primitive, real, zero-free in the box of margin `1/400`), and
* `‖G_{tw one1 q}(y)‖ ≤ y^{1/2+ε}` for every `y ∈ [Y, Y^J]`.

Quantifiers: `ε`, `J` and `a` are fixed, then `Y`, then `q`; the same `q` serves every `y` in the window.

The family is `PPset 8 3 (exp(a Y^{ε/5}))`. The upstream theorems are applied at the single anchor
`x = Y^J` with `ε₁ = ε/J`, for which `x^{ε₁/5} = Y^{ε/5}`:
`mean_square_of_pnt_progressions` (count of the family and the mean square of the smoothed sums),
`twist_bound`, `box_tail_bound`, `boxCountHyp_outright`. The window is covered by `window_count`
and `window_single`.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

noncomputable section

namespace JustRH

open Finset Classical Filter
open Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds
open Formalism.HermitianLattices.ZeroFreeRegionGL2

theorem stage1_family (ε J a : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (hJ : 1 < J) (ha : 0 < a)
    (ha1 : a ≤ 1) :
    ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, ∃ (q : ℕ) (_ : Fact q.Prime), q % 8 = 3 ∧
      Real.exp (a * Y ^ (ε / 5)) ^ (1 / 2 : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ Real.exp (a * Y ^ (ε / 5)) ∧
      (∀ (t : ℕ) [NeZero t] (θ : DirichletCharacter ℂ t), t ∣ 8 → θ.IsPrimitive → θ ^ 2 = 1 →
        GoodFor (8 * Real.exp (a * Y ^ (ε / 5))) (tw θ q)) ∧
      ∀ y ∈ Set.Icc Y (Y ^ J), ‖Gchi (tw one1 q) y‖ ≤ y ^ (1 / 2 + ε) := by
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
  -- thresholds
  have ev := (eventually_ge_atTop (max 64 (max (max xms xt) (max xtw (xθ + 2))))).and
    ((ev_log_pow_le (1 / 4 * J ^ 2 * Real.log 8 / a) (ε / 5) (by positivity) 2).and
    ((ev_rpow_ge (1 / a) (ε / 30) (by positivity)).and
    ((ev_rpow_ge 7 (ε / 5) (by positivity)).and
    ((ev_rpow_ge 2 (ε / 20) (by positivity)).and
    ((ev_log_pow_le (4 * J / a) (ε / 5) (by positivity) 1).and
    ((ev_log_pow_le (256 * Cms * J) (2 * ε) (by positivity) 1).and
    ((ev_log_pow_le (1024 * Cθ * J ^ 2) (2 * ε) (by positivity) 2).and
    (ev_rpow_ge (32 * K * |Cb| / a) (ε / 5) (by positivity)))))))))
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨Y₀, fun Y hY => ?_⟩
  obtain ⟨c1, c3, c3a, c4, c5, c6, c7, c8, c10⟩ := hY₀ Y hY
  simp only [max_le_iff] at c1
  obtain ⟨hY64, ⟨hYms, hYt⟩, hYtw, hYθ⟩ := c1
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  set L := Real.log Y with hLdef
  have hL1 : 1 ≤ L := by
    have h1 : Real.exp 1 ≤ Y := by
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  set x := Y ^ J with hxdef
  have hYx : Y ≤ x := Real.self_le_rpow_of_one_le hY1 hJ.le
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlogx : Real.log x = J * L := Real.log_rpow hY0 J
  set Lx := Real.log x with hLxdef
  have hLx1 : 1 ≤ Lx := by rw [hlogx]; nlinarith
  set z := Y ^ (ε / 5) with hzdef
  have hz7 : 7 ≤ z := c4
  have haz0 : 0 ≤ a * z := by positivity
  have haz : a * z ≤ z := by nlinarith
  set X := Real.exp (a * z) with hXdef
  have hX0 : 0 < X := Real.exp_pos _
  have hX1' : 1 ≤ X := by
    rw [hXdef]; exact Real.one_le_exp haz0
  have hlogX : Real.log X = a * z := Real.log_exp _
  have hxz5 : x ^ (ε₁ / 5) = z := rpow_anchor_div hY0.le hJne ε 5
  have hxz6 : x ^ (ε₁ / 6) = Y ^ (ε / 6) := rpow_anchor_div hY0.le hJne ε 6
  have hxz4 : x ^ (ε₁ / 4) = Y ^ (ε / 4) := rpow_anchor_div hY0.le hJne ε 4
  have hxε : x ^ ε₁ = Y ^ ε := rpow_anchor hY0.le hJne ε
  have hY6z : Y ^ (ε / 6) ≤ a * z := by
    have h1 : z = Y ^ (ε / 6) * Y ^ (ε / 30) := by
      rw [hzdef, ← Real.rpow_add hY0]; congr 1; ring
    have h2 : 1 / a ≤ Y ^ (ε / 30) := c3a
    have h3 : 1 ≤ a * Y ^ (ε / 30) := by
      rw [div_le_iff₀ ha] at h2; linarith
    have h4 : 0 ≤ Y ^ (ε / 6) := Real.rpow_nonneg hY0.le _
    calc Y ^ (ε / 6) = Y ^ (ε / 6) * 1 := (mul_one _).symm
      _ ≤ Y ^ (ε / 6) * (a * Y ^ (ε / 30)) := mul_le_mul_of_nonneg_left h3 h4
      _ = a * z := by rw [h1]; ring
  set PP := PPset 8 3 X with hPPdef
  -- upstream size hypotheses at the anchor
  have hX1 : (1 / 4) * Real.log x ^ 2 * Real.log ((8 : ℕ) : ℝ) ≤ Real.log X := by
    rw [hlogX, show Real.log x = J * L from hlogx]
    have : (1 / 4 * J ^ 2 * Real.log 8) * L ^ 2 ≤ a * z := by
      have h := c3
      rw [div_mul_eq_mul_div, div_le_iff₀ ha] at h
      linarith
    have e : (1 / 4 : ℝ) * (J * L) ^ 2 * Real.log ((8 : ℕ) : ℝ) = (1 / 4 * J ^ 2 * Real.log 8) * L ^ 2 := by
      push_cast; ring
    rw [e]; exact this
  have hX2 : x ^ (ε₁ / 6) ≤ Real.log X := by rw [hxz6, hlogX]; exact hY6z
  have hX3 : Real.log X ≤ x ^ (ε₁ / 5) * Real.log x ^ 2 := by
    change Real.log X ≤ x ^ (ε₁ / 5) * Lx ^ 2
    rw [hxz5, hlogX]
    have : (1 : ℝ) ≤ Lx ^ 2 := by nlinarith
    have hz0 : 0 ≤ z := by linarith
    nlinarith
  have hcop : Nat.Coprime 3 8 := by decide
  have hsm : ∀ p : ℕ, p.Prime → p ∣ 8 → (p : ℝ) ≤ x ^ (ε₁ / 5) ∨ x ^ 400 < (p : ℝ) := by
    intro p hp hp8
    left
    have h2 : p = 2 := by
      have : p ∣ 2 ^ 3 := by simpa using hp8
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)
    rw [hxz5, h2]; push_cast; linarith
  have hxms : xms ≤ x := hYms.trans hYx
  have hxt : xt ≤ x := hYt.trans hYx
  have hxtw : xtw ≤ x := hYtw.trans hYx
  obtain ⟨hcount, hmsq⟩ := hMS x X 8 3 (fun n => one1 (n : ZMod 1)) hxms (dvd_refl 8) hsm hcop
    (by norm_num) hX1 hX2 hX3 (fun n => DirichletCharacter.norm_le_one one1 _)
    (fun a b => by push_cast; exact map_mul _ _ _)
  obtain ⟨ns0, htw0⟩ := hTW x X 8 3 hxtw (by norm_num) (dvd_refl 8) hcop hX1 hX2 hX3
  have hPc : (0 : ℝ) ≤ (PP.card : ℝ) := Nat.cast_nonneg _
  -- members of the family
  have hmem : ∀ q ∈ PP, q.Prime ∧ q % 8 = 3 ∧ X ^ (1 / 2 : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ X := by
    intro q hq
    obtain ⟨h1, h2, h3, h4⟩ := mem_PPset hX0.le hq
    exact ⟨h1, by simpa using h2, h3, h4⟩
  have hsqrtX : x ^ 2 ≤ X ^ (1 / 2 : ℝ) := by
    rw [hXdef, ← Real.exp_mul]
    have h1 : x ^ 2 = Real.exp (2 * (J * L)) := by
      have e : Real.exp (J * L) = x := by rw [← hlogx]; exact Real.exp_log hx0
      rw [← e, ← Real.exp_nat_mul]; norm_num
    rw [h1]
    apply Real.exp_le_exp.mpr
    have : 4 * J * L ≤ a * z := by
      have h := c6
      rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ ha] at h
      linarith
    linarith
  -- the anchor exceptions
  set TA := x ^ (1 / 2 + ε) / 8 with hTAdef
  have hTA0 : 0 < TA := by positivity
  set A := PP.filter fun q => TA < SSn one1 x q with hAdef
  have hxpow : x ^ (1 / 2 + ε) * x ^ (1 / 2 + ε) = x * x ^ (2 * ε) := by
    rw [← Real.rpow_add hx0]
    have : (1 / 2 + ε + (1 / 2 + ε) : ℝ) = 1 + 2 * ε := by ring
    rw [this, Real.rpow_add hx0, Real.rpow_one]
  have hY2ε : Y ^ (2 * ε) ≤ x ^ (2 * ε) := Real.rpow_le_rpow hY0.le hYx (by positivity)
  have hA : (A.card : ℝ) ≤ PP.card / 4 := by
    have h := anchor_count one1 PP hTA0 hmsq
    refine h.trans (quarter_of_le (pow_pos hTA0 2) hPc ?_)
    have e : TA ^ 2 = x * x ^ (2 * ε) / 64 := by
      rw [hTAdef, div_pow, sq, hxpow]; norm_num
    rw [e]
    have h7 : 256 * Cms * J * L ^ 1 ≤ Y ^ (2 * ε) := c7
    rw [pow_one] at h7
    have h7' : 256 * Cms * Lx ≤ x ^ (2 * ε) := by rw [hlogx]; nlinarith
    have : 4 * (Cms * x * Lx) = x * (256 * Cms * Lx) / 64 := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h7' hx0.le) (by norm_num)
  -- the window exceptions
  set TB := Y ^ (2 * ε) / 64 with hTBdef
  have hTB0 : 0 < TB := by positivity
  set B := PP.filter fun q => TB < Wq one1 Y x q with hBdef
  have hη0 : (0 : ℝ) ≤ x ^ (-3 : ℝ) := Real.rpow_nonneg hx0.le _
  have hfloorx : x ≤ (⌊x ^ 400⌋₊ : ℝ) := by
    have h1 : x ^ 400 - 1 < (⌊x ^ 400⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hx2 : (2 : ℝ) ≤ x := by linarith
    have h2 : x ^ 2 ≤ x ^ 400 := pow_le_pow_right₀ hx1 (by norm_num)
    nlinarith
  have hB : (B.card : ℝ) ≤ PP.card / 4 := by
    have h := window_count (C := Cθ) (x₀ := xθ) hTH hCθ.le one1 PP 8 3 ns0 (Y := Y) (X := x)
      (y := z) (η := x ^ (-3 : ℝ)) (T := TB) hYθ (by linarith) hYx (dvd_refl 8) hcop (by linarith)
      (by
        intro p hp hp8
        rcases hsm p hp hp8 with h | h
        · left; rw [← hxz5]; exact h
        · right; exact h)
      (by
        intro q hq
        obtain ⟨h1, h2, h3, _⟩ := hmem q hq
        exact ⟨h1, by simpa using h2, lt_of_le_of_lt hsqrtX h3⟩)
      hη0
      (by
        intro s hs1 hs2 hs3 hs4 hs5 hs6
        refine htw0 s hs1 hs2 hs3 hs4 ?_ hs6
        have : (s : ℝ) ≤ ((⌊x ^ 400⌋₊ ^ 2 : ℕ) : ℝ) := by
          push_cast
          nlinarith
        exact_mod_cast this)
      hTB0
    refine h.trans (quarter_of_le hTB0 hPc ?_)
    -- size of the mean
    have hfl : Y / 2 ≤ (⌊Y⌋₊ : ℝ) := by
      have := Nat.sub_one_lt_floor Y
      linarith
    have hfl0 : (0 : ℝ) < (⌊Y⌋₊ : ℝ) := by linarith
    have hz2 : z ^ 2 ≤ Y / 4 := by
      have h1 : z ^ 2 = Y ^ (2 * ε / 5) := by
        rw [hzdef, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; congr 1; push_cast; ring
      have h2 : Y ^ (2 * ε / 5) ≤ Y ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      have h3 : Y ^ (1 / 2 : ℝ) = Real.sqrt Y := (Real.sqrt_eq_rpow Y).symm
      have h4 : (8 : ℝ) ≤ Real.sqrt Y := by
        rw [show (8 : ℝ) = Real.sqrt 64 by
          rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hY64
      have h5 : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY0.le
      rw [h1]
      nlinarith
    have t2 : z ^ 2 * Lx ^ 2 * (2 / (⌊Y⌋₊ : ℝ)) ≤ Lx ^ 2 := by
      have h1 : 2 / (⌊Y⌋₊ : ℝ) ≤ 4 / Y := by
        rw [div_le_div_iff₀ hfl0 hY0]; linarith
      have h2 : z ^ 2 * (4 / Y) ≤ 1 := by
        rw [mul_div_assoc', div_le_one hY0]; linarith
      have hL2 : 0 ≤ Lx ^ 2 := sq_nonneg _
      have hz20 : 0 ≤ z ^ 2 := sq_nonneg _
      calc z ^ 2 * Lx ^ 2 * (2 / (⌊Y⌋₊ : ℝ)) ≤ z ^ 2 * Lx ^ 2 * (4 / Y) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (z ^ 2 * (4 / Y)) * Lx ^ 2 := by ring
        _ ≤ 1 * Lx ^ 2 := mul_le_mul_of_nonneg_right h2 hL2
        _ = Lx ^ 2 := one_mul _
    have t3 : x ^ (-3 : ℝ) * Lx ^ 2 * x ≤ Lx ^ 2 := by
      have h1 : x ^ (-3 : ℝ) ≤ x ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have h2 : x ^ (-1 : ℝ) * x = 1 := by
        rw [Real.rpow_neg_one, inv_mul_cancel₀ hx0.ne']
      have hL2 : 0 ≤ Lx ^ 2 := sq_nonneg _
      calc x ^ (-3 : ℝ) * Lx ^ 2 * x = (x ^ (-3 : ℝ) * x) * Lx ^ 2 := by ring
        _ ≤ (x ^ (-1 : ℝ) * x) * Lx ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hx0.le) hL2
        _ = Lx ^ 2 := by rw [h2, one_mul]
    have t1 : Lx * (1 + Lx) ≤ 2 * Lx ^ 2 := by nlinarith
    have h8 : 1024 * Cθ * J ^ 2 * L ^ 2 ≤ Y ^ (2 * ε) := c8
    have h8' : 1024 * Cθ * Lx ^ 2 ≤ Y ^ (2 * ε) := by rw [hlogx]; nlinarith
    have hsum : Lx * (1 + Lx) + z ^ 2 * Lx ^ 2 * (2 / (⌊Y⌋₊ : ℝ)) + x ^ (-3 : ℝ) * Lx ^ 2 * x
        ≤ 4 * Lx ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_left hsum hCθ.le
    rw [hTBdef]
    linarith
  -- the box exceptions
  set Q := 8 * X with hQdef
  have hbox : ∀ (t : ℕ) [NeZero t], t ∣ 8 →
      ∀ q ∈ PP, q % 4 = 3 ∧ q.Coprime t ∧ ((t * q : ℕ) : ℝ) ≤ Q := by
    intro t _ ht q hq
    obtain ⟨h1, h2, _, h4⟩ := hmem q hq
    refine ⟨by omega, ?_, ?_⟩
    · have hq2 : Nat.Coprime q 2 := by
        rw [Nat.coprime_comm, Nat.coprime_two_left]
        exact Nat.odd_iff.mpr (by omega)
      have : Nat.Coprime q 8 := by
        have := Nat.Coprime.pow_right 3 hq2
        simpa using this
      exact this.coprime_dvd_right ht
    · have ht8 : (t : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_dvd (by norm_num) ht
      push_cast
      rw [hQdef]
      exact mul_le_mul ht8 h4 (Nat.cast_nonneg _) (by norm_num)
  set Bad := badAll 1 Q PP ∪ badAll 2 Q PP ∪ badAll 4 Q PP ∪ badAll 8 Q PP with hBaddef
  have hbc0 := boxConst_nonneg hBC Q
  have hBad : (Bad.card : ℝ) ≤ K * (Cb * Q ^ (1 / 4 : ℝ)) := by
    have h1 := badAll_card hBC 1 Q PP (hbox 1 (by norm_num))
    have h2 := badAll_card hBC 2 Q PP (hbox 2 (by norm_num))
    have h4 := badAll_card hBC 4 Q PP (hbox 4 (by norm_num))
    have h8 := badAll_card hBC 8 Q PP (hbox 8 (by norm_num))
    have hu : (Bad.card : ℝ) ≤ ((badAll 1 Q PP).card : ℝ) + (badAll 2 Q PP).card
        + (badAll 4 Q PP).card + (badAll 8 Q PP).card := by
      have a1 := Finset.card_union_le (badAll 1 Q PP ∪ badAll 2 Q PP ∪ badAll 4 Q PP) (badAll 8 Q PP)
      have a2 := Finset.card_union_le (badAll 1 Q PP ∪ badAll 2 Q PP) (badAll 4 Q PP)
      have a3 := Finset.card_union_le (badAll 1 Q PP) (badAll 2 Q PP)
      have : Bad.card ≤ (badAll 1 Q PP).card + (badAll 2 Q PP).card
          + (badAll 4 Q PP).card + (badAll 8 Q PP).card := by rw [hBaddef]; omega
      exact_mod_cast this
    rw [hK]
    have e : ((Fintype.card (DirichletCharacter ℂ 1) : ℝ) + Fintype.card (DirichletCharacter ℂ 2)
        + Fintype.card (DirichletCharacter ℂ 4) + Fintype.card (DirichletCharacter ℂ 8))
        * (Cb * Q ^ (1 / 4 : ℝ)) =
        (Fintype.card (DirichletCharacter ℂ 1) : ℝ) * (Cb * Q ^ (1 / 4 : ℝ))
        + (Fintype.card (DirichletCharacter ℂ 2) : ℝ) * (Cb * Q ^ (1 / 4 : ℝ))
        + (Fintype.card (DirichletCharacter ℂ 4) : ℝ) * (Cb * Q ^ (1 / 4 : ℝ))
        + (Fintype.card (DirichletCharacter ℂ 8) : ℝ) * (Cb * Q ^ (1 / 4 : ℝ)) := by ring
    rw [e]
    linarith only [hu, h1, h2, h4, h8]
  have hBad' : (Bad.card : ℝ) < PP.card / 2 := by
    have hX4 : 0 < X ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hX0 _
    have hQ4 : Q ^ (1 / 4 : ℝ) ≤ 8 * X ^ (1 / 4 : ℝ) := by
      rw [hQdef, Real.mul_rpow (by norm_num) hX0.le]
      have : (8 : ℝ) ^ (1 / 4 : ℝ) ≤ (8 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at this
      exact mul_le_mul_of_nonneg_right this hX4.le
    have hXhalf : 16 * K * |Cb| < X ^ (1 / 2 : ℝ) := by
      rw [hXdef, ← Real.exp_mul]
      have := Real.add_one_le_exp (a * z * (1 / 2))
      have hc : 32 * K * |Cb| ≤ a * z := by
        have h := c10
        rw [div_le_iff₀ ha] at h
        linarith
      linarith
    have hX910 : X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) ≤ X ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_add hX0]
      exact Real.rpow_le_rpow_of_exponent_le hX1' (by norm_num)
    have hQn : 0 ≤ Q ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
    have h1 : K * (Cb * Q ^ (1 / 4 : ℝ)) ≤ K * |Cb| * (8 * X ^ (1 / 4 : ℝ)) := by
      have : Cb * Q ^ (1 / 4 : ℝ) ≤ |Cb| * (8 * X ^ (1 / 4 : ℝ)) :=
        mul_le_mul (le_abs_self _) hQ4 hQn (abs_nonneg _)
      calc K * (Cb * Q ^ (1 / 4 : ℝ)) ≤ K * (|Cb| * (8 * X ^ (1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left this hK0
        _ = _ := by ring
    have h2 : K * |Cb| * (8 * X ^ (1 / 4 : ℝ)) < X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) / 2 := by
      have := mul_lt_mul_of_pos_left hXhalf hX4
      linarith only [this]
    calc (Bad.card : ℝ) ≤ K * (Cb * Q ^ (1 / 4 : ℝ)) := hBad
      _ ≤ K * |Cb| * (8 * X ^ (1 / 4 : ℝ)) := h1
      _ < X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) / 2 := h2
      _ ≤ X ^ (9 / 10 : ℝ) / 2 := div_le_div_of_nonneg_right hX910 (by norm_num)
      _ ≤ PP.card / 2 := div_le_div_of_nonneg_right hcount (by norm_num)
  -- choose q
  have hcard : (A ∪ B ∪ Bad).card < PP.card := by
    have a1 := Finset.card_union_le (A ∪ B) Bad
    have a2 := Finset.card_union_le A B
    have : ((A ∪ B ∪ Bad).card : ℝ) < PP.card := by
      have : ((A ∪ B ∪ Bad).card : ℝ) ≤ (A.card : ℝ) + B.card + Bad.card := by
        exact_mod_cast a1.trans (by omega)
      linarith
    exact_mod_cast this
  obtain ⟨q, hqPP, hqU⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_union, not_or] at hqU
  obtain ⟨⟨hqA, hqB⟩, hqBad⟩ := hqU
  obtain ⟨hqp, hq8, hqlo, hqhi⟩ := hmem q hqPP
  haveI hF : Fact q.Prime := ⟨hqp⟩
  have hq2 : q ≠ 2 := by rintro rfl; norm_num at hq8
  have hgood : ∀ (t : ℕ) [NeZero t] (θ : DirichletCharacter ℂ t), t ∣ 8 → θ.IsPrimitive →
      θ ^ 2 = 1 → GoodFor Q (tw θ q) ∧ tw θ q ≠ 1 := by
    intro t _ θ ht hθ1 hθ2
    obtain ⟨_, hc, hQ⟩ := hbox t ht q hqPP
    have ht4 : t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 8 := by
      have h1 : t ∈ Nat.divisors 8 := Nat.mem_divisors.mpr ⟨ht, by norm_num⟩
      have h2 : Nat.divisors 8 = {1, 2, 4, 8} := by decide
      rw [h2] at h1
      simpa using h1
    have hnb : q ∉ badAll t Q PP := by
      rw [hBaddef] at hqBad
      simp only [Finset.mem_union, not_or] at hqBad
      obtain ⟨⟨⟨b1, b2⟩, b4⟩, b8⟩ := hqBad
      rcases ht4 with rfl | rfl | rfl | rfl
      · exact b1
      · exact b2
      · exact b4
      · exact b8
    exact good_of_not_bad θ Q PP q hθ1 hθ2 hq2 hc hQ hqPP hnb
  refine ⟨q, hF, hq8, hqlo, hqhi, ?_, ?_⟩
  · intro t inst θ ht h1 h2
    exact (hgood t θ ht h1 h2).1
  -- the window
  have hg1 := hgood 1 one1 (by norm_num) DirichletCharacter.isPrimitive_one_level_one (one_pow 2)
  have hSA : SSn one1 x q ≤ TA := by
    by_contra h
    exact hqA (Finset.mem_filter.mpr ⟨hqPP, not_le.mp h⟩)
  have hWB : Wq one1 Y x q ≤ TB := by
    by_contra h
    exact hqB (Finset.mem_filter.mpr ⟨hqPP, not_le.mp h⟩)
  have hlogQ : Real.log Q = Real.log 8 + a * z := by
    rw [hQdef, Real.log_mul (by norm_num) hX0.ne', hlogX]
  have hw1 : x ^ (ε₁ / 6) ≤ Real.log Q := by
    rw [hxz6, hlogQ]
    have : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    linarith only [this, hY6z]
  have hw2 : Real.log Q ≤ x ^ (ε₁ / 4) := by
    rw [hxz4, hlogQ]
    have h1 : Y ^ (ε / 4) = z * Y ^ (ε / 20) := by
      rw [hzdef, ← Real.rpow_add hY0]; congr 1; ring
    have h2 : (2 : ℝ) ≤ Y ^ (ε / 20) := c5
    have h3 := log_eight_le
    rw [h1]
    nlinarith only [h2, h3, hz7, haz]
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
  have hY2 : (2 : ℝ) ≤ Y := by linarith only [hY64]
  have hεh : ε ≤ 1 / 2 := by linarith only [hε1]
  obtain ⟨hwin, _⟩ := window_single hBT hxt hx1 hw1 hw2 hlast hY2 hε
    hεh one1 q hg1.1 hg1.2 hSA hWB
  intro y hy
  have h := hwin y hy
  have hy0 : 0 ≤ y ^ (1 / 2 + ε) := Real.rpow_nonneg (by linarith only [hy.1, hY0]) _
  linarith only [h, hy0]

end JustRH
