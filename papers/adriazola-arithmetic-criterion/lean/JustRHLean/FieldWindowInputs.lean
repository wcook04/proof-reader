import JustRHLean.TrivialDecay
import JustRHLean.Upstream.Formalism.ZeroFreeRegion.LogDerivRegion

/-!
# JustRH §4: the inputs of `prop:field-window`

`field_window_of_inputs` has four inputs with common constants `c₁, C₁`:
`Prop53Input c₁ C₁`, `TrivialDecayInput c₁ C₁`, `Stage1Input ε J`, `Stage2Input ε J`.

This file closes `TrivialDecayInput`. The source is
`Formalism.ZF.gzPNT` of `leanprover-community/riemann-hypothesis` at revision `40e56bab`
(`src/Formalism/ZeroFreeRegion/LogDerivRegion.lean`), ported under the pins of this project:
`∃ c K, 0 < c ∧ ∀ y ≥ 2, |Gz y| ≤ K y exp(-c √(log y))`, where `Formalism.Gz` is the function `G`
of (2.1). Both `Prop53Input` and `TrivialDecayInput` survive a decrease of `c₁` and an increase of
`C₁`, so the two statements share constants, and `field_window_of_three_inputs` has the three
remaining inputs `Prop53Input`, `Stage1Input`, `Stage2Input`.
-/

noncomputable section
namespace JustRH
open Real

/-- The upstream function `Gz` is the function `G` of (2.1). -/
theorem Gz_eq_G (x : ℝ) : Formalism.Gz x = G x := rfl

/-- The prime number theorem with classical error term for `G`
(`Formalism.ZF.gzPNT` at `40e56bab`). -/
theorem G_decay : ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ y : ℝ, 2 ≤ y → |G y| ≤ K * y * Real.exp (-c * Real.sqrt (Real.log y)) := by
  obtain ⟨c, K, hc, h⟩ := Formalism.ZF.gzPNT
  refine ⟨c, max K 1, hc, lt_max_of_lt_right one_pos, fun y hy => ?_⟩
  have h1 := h y hy
  rw [Gz_eq_G] at h1
  refine h1.trans ?_
  have hy0 : 0 ≤ y := by linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hy0)
    (Real.exp_pos _).le

/-- The function `c ↦ 8/c² (1 + c s/2) exp(-c s/2)` of `thinBound` decreases in `c`. -/
lemma decayFactor_anti {c c' s : ℝ} (hc' : 0 < c') (hcc : c' ≤ c) (hs : 0 ≤ s) :
    8 / c ^ 2 * (1 + c * s / 2) * Real.exp (-c * s / 2) ≤
      8 / c' ^ 2 * (1 + c' * s / 2) * Real.exp (-c' * s / 2) := by
  have hc : 0 < c := hc'.trans_le hcc
  have key : (1 + c * s / 2) * Real.exp (-c * s / 2) ≤ (1 + c' * s / 2) * Real.exp (-c' * s / 2) := by
    have hd : 0 ≤ (c - c') * s / 2 := by
      have := mul_nonneg (sub_nonneg.2 hcc) hs
      linarith
    have h1 : Real.exp (-c * s / 2) = Real.exp (-c' * s / 2) * Real.exp (-((c - c') * s / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : (1 + (c - c') * s / 2) * Real.exp (-((c - c') * s / 2)) ≤ 1 := by
      have h3 : 1 + (c - c') * s / 2 ≤ Real.exp ((c - c') * s / 2) := by
        have := Real.add_one_le_exp ((c - c') * s / 2); linarith
      calc (1 + (c - c') * s / 2) * Real.exp (-((c - c') * s / 2))
          ≤ Real.exp ((c - c') * s / 2) * Real.exp (-((c - c') * s / 2)) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hpos : 0 ≤ 1 + c' * s / 2 := by
      have := mul_nonneg hc'.le hs; linarith
    have h4 : 1 + c * s / 2 ≤ (1 + c' * s / 2) * (1 + (c - c') * s / 2) := by
      have : 0 ≤ (c' * s / 2) * ((c - c') * s / 2) :=
        mul_nonneg (by have := mul_nonneg hc'.le hs; linarith) hd
      nlinarith
    rw [h1]
    calc (1 + c * s / 2) * (Real.exp (-c' * s / 2) * Real.exp (-((c - c') * s / 2)))
        ≤ ((1 + c' * s / 2) * (1 + (c - c') * s / 2)) *
            (Real.exp (-c' * s / 2) * Real.exp (-((c - c') * s / 2))) :=
          mul_le_mul_of_nonneg_right h4 (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
      _ = (1 + c' * s / 2) * Real.exp (-c' * s / 2) *
            ((1 + (c - c') * s / 2) * Real.exp (-((c - c') * s / 2))) := by ring
      _ ≤ (1 + c' * s / 2) * Real.exp (-c' * s / 2) * 1 :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hpos (Real.exp_pos _).le)
      _ = (1 + c' * s / 2) * Real.exp (-c' * s / 2) := mul_one _
  have h8 : 8 / c ^ 2 ≤ 8 / c' ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hc' 2)
      (pow_le_pow_left₀ hc'.le hcc 2)
  have hk0 : 0 ≤ (1 + c * s / 2) * Real.exp (-c * s / 2) :=
    mul_nonneg (by have := mul_nonneg hc.le hs; linarith) (Real.exp_pos _).le
  calc 8 / c ^ 2 * (1 + c * s / 2) * Real.exp (-c * s / 2)
      = 8 / c ^ 2 * ((1 + c * s / 2) * Real.exp (-c * s / 2)) := by ring
    _ ≤ 8 / c' ^ 2 * ((1 + c' * s / 2) * Real.exp (-c' * s / 2)) :=
        mul_le_mul h8 key hk0 (by positivity)
    _ = 8 / c' ^ 2 * (1 + c' * s / 2) * Real.exp (-c' * s / 2) := by ring

/-- `thinBound` increases when `c₁` decreases and `C₁` increases. -/
lemma thinBound_mono {c1 C1 c1' C1' lam cstar y : ℝ} (hc1' : 0 < c1') (hcc : c1' ≤ c1)
    (hC1 : 0 ≤ C1) (hCC : C1 ≤ C1') (hlam : 1 ≤ lam) (hy : 2 ≤ y) :
    thinBound c1 C1 lam cstar y ≤ thinBound c1' C1' lam cstar y := by
  have hc1 : 0 < c1 := hc1'.trans_le hcc
  have hlam0 : 0 < lam := by linarith
  have hL : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  unfold thinBound
  have hA : 2 * lam / c1 * Real.exp (-c1 * Real.log y / (2 * lam)) ≤
      2 * lam / c1' * Real.exp (-c1' * Real.log y / (2 * lam)) := by
    have h1 : 2 * lam / c1 ≤ 2 * lam / c1' :=
      div_le_div_of_nonneg_left (by positivity) hc1' hcc
    have h2 : Real.exp (-c1 * Real.log y / (2 * lam)) ≤ Real.exp (-c1' * Real.log y / (2 * lam)) := by
      apply Real.exp_le_exp.2
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := mul_le_mul_of_nonneg_right hcc hL
      linarith
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  have hB := decayFactor_anti (s := Real.sqrt (Real.log y)) hc1' hcc (Real.sqrt_nonneg _)
  have hsum0 : 0 ≤ 2 * lam / c1 * Real.exp (-c1 * Real.log y / (2 * lam)) +
      8 / c1 ^ 2 * (1 + c1 * Real.sqrt (Real.log y) / 2) *
        Real.exp (-c1 * Real.sqrt (Real.log y) / 2) := by
    have h0 : 0 ≤ c1 * Real.sqrt (Real.log y) := mul_nonneg hc1.le (Real.sqrt_nonneg _)
    positivity
  have hl4 : 0 ≤ C1' * lam ^ 4 := mul_nonneg (hC1.trans hCC) (by positivity)
  have hCl : C1 * lam ^ 4 ≤ C1' * lam ^ 4 := mul_le_mul_of_nonneg_right hCC (by positivity)
  have := mul_le_mul hCl (add_le_add hA hB) hsum0 hl4
  linarith

/-- `Prop53Input` survives a decrease of `c₁` and an increase of `C₁`. -/
theorem prop53Input_mono {c1 C1 c1' C1' : ℝ} (h : Prop53Input c1 C1) (hc1' : 0 < c1')
    (hcc : c1' ≤ c1) (hCC : C1 ≤ C1') : Prop53Input c1' C1' := by
  obtain ⟨_, hc1h, hC1, h53⟩ := h
  refine ⟨hc1', hcc.trans hc1h, hC1.trans hCC, ?_⟩
  intro N _ χ hN hχ lam cstar hlam hcs hcs' hz y hy
  exact (h53 N χ hN hχ lam cstar hlam hcs hcs' hz y hy).trans
    (thinBound_mono hc1' hcc (by linarith) hCC ((le_max_left _ _).trans hlam) hy)

/-- The paragraph after Proposition 5.3 of the long manuscript, for all small `c₁` and large `C₁`. -/
theorem trivialDecayInput_of_small : ∃ c0 K0 : ℝ, 0 < c0 ∧ 0 < K0 ∧
    ∀ c1 C1 : ℝ, 0 < c1 → c1 ≤ c0 → c1 ≤ 1 → K0 ≤ C1 → TrivialDecayInput c1 C1 := by
  obtain ⟨c, K, hc, hK, h⟩ := G_decay
  refine ⟨2 * c, K, by linarith, hK, fun c1 C1 hc1 hc1c hc11 hKC y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hs : 0 ≤ Real.sqrt (Real.log y) := Real.sqrt_nonneg _
  have h1 : |G y| / y ≤ K * Real.exp (-c * Real.sqrt (Real.log y)) := by
    rw [div_le_iff₀ hy0]
    have := h y hy
    linarith
  have h2 : Real.exp (-c * Real.sqrt (Real.log y)) ≤ Real.exp (-c1 * Real.sqrt (Real.log y) / 2) := by
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_right hc1c hs
    linarith
  have h3 : (1 : ℝ) ≤ 8 / c1 ^ 2 * (1 + c1 * Real.sqrt (Real.log y) / 2) := by
    have h4 : (1 : ℝ) ≤ 8 / c1 ^ 2 := by
      rw [le_div_iff₀ (pow_pos hc1 2)]
      nlinarith
    have h5 : (1 : ℝ) ≤ 1 + c1 * Real.sqrt (Real.log y) / 2 := by
      have := mul_nonneg hc1.le hs; linarith
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ 8 / c1 ^ 2 * (1 + c1 * Real.sqrt (Real.log y) / 2) :=
          mul_le_mul h4 h5 zero_le_one (by positivity)
  have hE : 0 < Real.exp (-c1 * Real.sqrt (Real.log y) / 2) := Real.exp_pos _
  calc |G y| / y ≤ K * Real.exp (-c * Real.sqrt (Real.log y)) := h1
    _ ≤ C1 * Real.exp (-c1 * Real.sqrt (Real.log y) / 2) :=
        mul_le_mul hKC h2 (Real.exp_pos _).le (hK.le.trans hKC)
    _ = C1 * (1 * Real.exp (-c1 * Real.sqrt (Real.log y) / 2)) := by ring
    _ ≤ C1 * (8 / c1 ^ 2 * (1 + c1 * Real.sqrt (Real.log y) / 2) *
          Real.exp (-c1 * Real.sqrt (Real.log y) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hE.le) (hK.le.trans hKC)

/-- `prop:field-window` from the three inputs `Prop53Input`, `Stage1Input`, `Stage2Input`. -/
theorem field_window_of_three_inputs (ε J : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 52) (hJ : 1 < J)
    (c1 C1 : ℝ) (h53 : Prop53Input c1 C1) (hS1 : Stage1Input ε J) (hS2 : Stage2Input ε J) :
    ∃ U₀ : ℝ, ∀ U ≥ U₀, ∃ q d : ℕ, ∃ (_ : Fact q.Prime) (_ : Fact d.Prime),
      AuxPrimes q d ∧
      (∀ y ∈ Set.Icc U (U ^ J),
        ‖Geta (chiNeg q) y‖ ≤ y ^ (1 / 2 + ε) ∧
        ‖Geta (chiNeg d) y‖ ≤ y ^ (1 / 2 + ε) ∧
        ‖Geta (chiNegProd q d) y‖ ≤ y ^ (1 / 2 + ε)) ∧
      ∀ x ∈ Set.Icc U (U ^ J), ∀ e : ℕ, IsLeastPowTwoExp e (x ^ (2 + 8 * ε)) →
        ∀ ψ : AuxGal e →* ℂˣ, ∀ y : ℝ, Real.exp (x ^ (ε / 3)) / 3 ≤ y →
          ‖Gprim (chiPsi q d e ψ) y‖ / y ≤ Real.exp (-(x ^ (ε / 8))) := by
  obtain ⟨c0, K0, hc0, _, htriv⟩ := trivialDecayInput_of_small
  have hc1 : 0 < c1 := h53.1
  have hc1h : c1 ≤ 1 / 2 := h53.2.1
  have hm : 0 < min c1 c0 := lt_min hc1 hc0
  exact field_window_of_inputs ε J hε hε' hJ (min c1 c0) (max C1 K0)
    (prop53Input_mono h53 hm (min_le_left _ _) (le_max_left _ _))
    (htriv _ _ hm (min_le_right _ _) ((min_le_left _ _).trans (by linarith)) (le_max_right _ _))
    hS1 hS2

end JustRH
