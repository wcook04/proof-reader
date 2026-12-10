import Mathlib
import JustRHLean.Prop53
import JustRHLean.StageClosed

/-!
# Proposition 4.2 (`prop:field-window`)

`field_window_of_stage_inputsA` is the proof of `field_window_of_stage_inputs` (`Prop53.lean`) with
the stage inputs in the scaled form `Stage1InputA ε J a`, `Stage2InputA ε J a`, `0 < a ≤ 1`. The
argument uses the upper bounds `log q ≤ U^{ε/5}`, `log d ≤ U^{ε/5} log² U` and the lower bound for
`log d`; these hold for every `a ≤ 1`.

`field_window` is Proposition 4.2 of Paper 1 as printed, for `0 < ε < 1/52` and `J > 1`. It takes
`a = 1/J²` and the theorems `stage1InputA`, `stage2InputA` of `StageClosed.lean`.
-/

noncomputable section

namespace JustRH

section FieldWindowClosed
open Real Filter DirichletCharacter

theorem field_window_of_stage_inputsA (ε J a : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 52) (_hJ : 1 < J)
    (_ha : 0 < a) (ha1 : a ≤ 1) (hS1 : Stage1InputA ε J a) (hS2 : Stage2InputA ε J a) :
    ∃ U₀ : ℝ, ∀ U ≥ U₀, ∃ q d : ℕ, ∃ (_ : Fact q.Prime) (_ : Fact d.Prime),
      AuxPrimes q d ∧
      (∀ y ∈ Set.Icc U (U ^ J),
        ‖Geta (chiNeg q) y‖ ≤ y ^ (1 / 2 + ε) ∧
        ‖Geta (chiNeg d) y‖ ≤ y ^ (1 / 2 + ε) ∧
        ‖Geta (chiNegProd q d) y‖ ≤ y ^ (1 / 2 + ε)) ∧
      ∀ x ∈ Set.Icc U (U ^ J), ∀ e : ℕ, IsLeastPowTwoExp e (x ^ (2 + 8 * ε)) →
        ∀ ψ : AuxGal e →* ℂˣ, ∀ y : ℝ, Real.exp (x ^ (ε / 3)) / 3 ≤ y →
          ‖Gprim (chiPsi q d e ψ) y‖ / y ≤ Real.exp (-(x ^ (ε / 8))) := by
  obtain ⟨c8, hc8, hc8'⟩ := exists_c8
  set cstar := min (1 / 400 : ℝ) c8 with hcstar
  have hcs0 : 0 < cstar := lt_min (by norm_num) hc8
  have hcs1 : cstar ≤ 1 / 400 := min_le_left _ _
  have hcs2 : cstar ≤ c8 := min_le_right _ _
  obtain ⟨c1₀, C1₀, h53₀⟩ := prop53At cstar hcs0 (by linarith)
  obtain ⟨c0, K0, hc0, _, htriv₀⟩ := trivialDecayInput_of_small
  set c1 : ℝ := min c1₀ c0 with hc1def
  set C1 : ℝ := max C1₀ K0 with hC1def
  have hc1pos : 0 < c1 := lt_min h53₀.1 hc0
  obtain ⟨hc1, hc1', hC1, h53⟩ :=
    prop53At_mono h53₀ hc1pos (min_le_left _ _) (le_max_left _ _)
  have htriv : TrivialDecayInput c1 C1 :=
    htriv₀ c1 C1 hc1pos (min_le_right _ _) (by linarith) (le_max_right _ _)
  obtain ⟨Y1, hS1⟩ := hS1
  obtain ⟨Y2, hS2⟩ := hS2
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.1
    (thin_eventually ε c1 C1 cstar hε hc1 (by linarith) hcs0)
  refine ⟨max (max Y1 Y2) (max X0 (max 8 (Real.exp 3))), fun U hU => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hU
  obtain ⟨⟨hUY1, hUY2⟩, hUX0, hU8, hUe3⟩ := hU
  have hU1 : 1 ≤ U := by linarith
  have hU0 : 0 < U := by linarith
  have hlogU : 3 ≤ Real.log U := by
    have := Real.log_le_log (Real.exp_pos 3) hUe3; rwa [Real.log_exp] at this
  obtain ⟨q, hq, hq8, hqloA, hqhiA, hqwin, hRZ1⟩ := hS1 U hUY1
  obtain ⟨d, hd, hd16, hqd, hdlo, hdhi, hdwin, hRZ2⟩ := hS2 U hUY2 q hq hq8 hqloA hqhiA
  have hPU : 0 < U ^ (ε / 5) := Real.rpow_pos_of_pos hU0 _
  have hqhi : Real.log (q : ℝ) ≤ U ^ (ε / 5) := by
    have := mul_nonneg (sub_nonneg.2 ha1) hPU.le
    linarith
  have hne : q ≠ d := by
    rintro rfl
    have : U ^ (ε / 5) * 9 ≤ U ^ (ε / 5) * Real.log U ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hPU.le
    linarith
  refine ⟨q, d, hq, hd, ⟨hne, hq8, hd16, hqd⟩, fun y hy => ?_, ?_⟩
  · exact ⟨hqwin y hy, (hdwin y hy).1, (hdwin y hy).2⟩
  intro x hx e he ψ y hy
  have hxU : U ≤ x := hx.1
  have hx8 : 8 ≤ x := by linarith
  have hlogx : 3 ≤ Real.log x := hlogU.trans (Real.log_le_log hU0 hxU)
  obtain ⟨hy2, htrivb, hthin⟩ := hX0 x (by linarith) y hy
  have hy0 : 0 < y := by linarith
  have hlam := log_auxLevel_le (q := q) (d := d) (e := e) hε hε' hU1 hxU hq.out.pos hd.out.pos
    hqhi hdhi he hx8 hlogx
  set χ := chiPsi q d e ψ
  unfold Gprim
  split_ifs with hcond
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact (htriv y hy2).trans htrivb
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  set N := χ.conductor with hN
  set χ₀ := χ.primitiveCharacter
  have hp : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hN0 : N ≠ 0 := NeZero.ne N
  have hN2 : N ≠ 2 := prim_level_ne_two χ₀ hp
  have hN3 : 3 ≤ N := by omega
  have hdvd : N ∣ auxLevel q d e := χ.conductor_dvd_level
  have hlevel : auxLevel q d e = 2 ^ (e + 2) * (q * d) := by
    simp only [auxLevel, levelM]; ring
  have hlogN : Real.log N ≤ Real.log (auxLevel q d e) := by
    apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hN0)
    exact_mod_cast Nat.le_of_dvd (by simp [auxLevel, levelM, hq.out.pos, hd.out.pos]) hdvd
  have hP1 : 1 ≤ 6 * x ^ (ε / 5) * Real.log x ^ 2 := by
    have : 1 ≤ x ^ (ε / 5) := Real.one_le_rpow (by linarith) (by positivity)
    nlinarith
  have hzero : ¬ IsRealChar χ₀ ∨ ∀ β : ℝ, 1 - cstar < β → β < 1 →
      DirichletCharacter.LFunction χ₀ β ≠ 0 := by
    by_cases hreal : IsRealChar χ₀
    · right
      intro β hβ1 hβ2
      have hβ' : 1 - 1 / 400 < β := by linarith
      by_cases hdN : d ∣ N
      · exact hRZ2 N χ₀ hp hreal ⟨e + 2, hlevel ▸ hdvd⟩ hdN β hβ' hβ2
      have hcopd : Nat.Coprime d N := (Nat.Prime.coprime_iff_not_dvd hd.out).2 hdN
      have hN1 : N ∣ 2 ^ (e + 2) * q := by
        rw [hlevel, ← mul_assoc] at hdvd
        exact hcopd.symm.dvd_of_dvd_mul_right hdvd
      by_cases hqN : q ∣ N
      · exact hRZ1 N χ₀ hp hreal ⟨e + 2, hN1⟩ hqN β hβ' hβ2
      have hcopq : Nat.Coprime q N := (Nat.Prime.coprime_iff_not_dvd hq.out).2 hqN
      have hN2' : N ∣ 2 ^ (e + 2) := hcopq.symm.dvd_of_dvd_mul_right hN1
      have h8 : N ≤ 8 := real_prim_two_pow_le_eight χ₀ hp hreal (e + 2) hN2'
      exact hc8' N h8 χ₀ (prim_ne_one χ₀ hp hN3) β (by linarith) hβ2
    · left; exact hreal
  have hb := h53 N χ₀ hN3 hp (max 1 (Real.log N)) le_rfl hzero y hy2
  exact hb.trans (hthin _ (le_max_left _ _) (max_le hP1 (hlogN.trans hlam)))

/-- JustRH §4, `prop:field-window` (Paper 1, Proposition 4.2). -/
theorem field_window (ε J : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 52) (hJ : 1 < J) :
    ∃ U₀ : ℝ, ∀ U ≥ U₀, ∃ q d : ℕ, ∃ (_ : Fact q.Prime) (_ : Fact d.Prime),
      AuxPrimes q d ∧
      (∀ y ∈ Set.Icc U (U ^ J),
        ‖Geta (chiNeg q) y‖ ≤ y ^ (1 / 2 + ε) ∧
        ‖Geta (chiNeg d) y‖ ≤ y ^ (1 / 2 + ε) ∧
        ‖Geta (chiNegProd q d) y‖ ≤ y ^ (1 / 2 + ε)) ∧
      ∀ x ∈ Set.Icc U (U ^ J), ∀ e : ℕ, IsLeastPowTwoExp e (x ^ (2 + 8 * ε)) →
        ∀ ψ : AuxGal e →* ℂˣ, ∀ y : ℝ, Real.exp (x ^ (ε / 3)) / 3 ≤ y →
          ‖Gprim (chiPsi q d e ψ) y‖ / y ≤ Real.exp (-(x ^ (ε / 8))) := by
  have hJ0 : 0 < J := by linarith
  have hJ2 : 1 ≤ J ^ 2 := by nlinarith
  have ha : 0 < 1 / J ^ 2 := by positivity
  have ha1 : 1 / J ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hJ2
  have haJ : 1 / J ^ 2 * J ^ 2 ≤ 2 := by
    rw [one_div, inv_mul_cancel₀ (by positivity)]; norm_num
  have hε4 : ε ≤ 1 / 4 := by linarith
  exact field_window_of_stage_inputsA ε J (1 / J ^ 2) hε hε' hJ ha ha1
    (stage1InputA ε J (1 / J ^ 2) hε hε4 hJ ha ha1)
    (stage2InputA ε J (1 / J ^ 2) hε hε4 hJ ha ha1 haJ)

end FieldWindowClosed

end JustRH
