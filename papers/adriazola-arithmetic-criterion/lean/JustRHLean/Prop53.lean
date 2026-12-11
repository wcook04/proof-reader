import JustRHLean.FieldWindowInputs
import JustRHLean.Upstream.Extract.SmoothWeightGeneral

/-!
# JustRH §4: Proposition 5.3 of the long manuscript, for a fixed `c_*`

`Prop53At cstar c1 C1` is the bound of Proposition 5.3 (`thinprop`) for one value of `c_*`:
for every primitive character `χ` modulo `N ≥ 3` that is not real or has no real zero in
`(1 - c_*, 1)`, every `λ ≥ max(1, log N)` and every `y ≥ 2`,
`‖G_χ(y)‖ / y ≤ thinBound c1 C1 λ c_* y`.

`prop53At` proves it for every `0 < c_* ≤ 1/2`, with constants `c1, C1` that depend on `c_*`.
The sources are two theorems of `leanprover-community/riemann-hypothesis` at `40e56bab`, compiled
under the pins of this project:

* `Formalism.ZeroFreeDirichlet.zFRDirichlet`
  (`src/Formalism/LandauZeroFreeBounds/NoZeroComplex.lean`), the zero-free region for Dirichlet
  `L`-functions with the description of the exceptional zero;
* `Formalism.LFunctionChainParameters.LBr2.smooth_weight_general`
  (`src/Formalism/SizeWindowBrackets/ChainSlopeWindows/PrimeCongruenceConditions.lean`), the bound
  `‖G_χ(y)‖ ≤ A y (log q + 2 + √(log y) + log y)³ exp(-(c₁/16) log y / (log q + 2 + √(log y)))`
  for characters without a zero in the region.

`Prop53Input c1 C1` of `AuxiliaryField.lean` asks for one pair `c1, C1` for all `c_*`. That
uniform statement is not proved here and stays open. `field_window_of_stage_inputs` shows that
`prop:field-window` uses one value of `c_*`, so `Prop53At` is enough for it.
-/

noncomputable section
namespace JustRH
open Real Formalism.ZeroFreeDirichlet

/-- Proposition 5.3 of the long manuscript for one value of `c_*`. -/
def Prop53At (cstar c1 C1 : ℝ) : Prop :=
  0 < c1 ∧ c1 ≤ 1 / 2 ∧ 1 ≤ C1 ∧
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), 3 ≤ N → χ.IsPrimitive →
    ∀ lam : ℝ, max 1 (Real.log N) ≤ lam →
      (¬ IsRealChar χ ∨ ∀ β : ℝ, 1 - cstar < β → β < 1 →
        DirichletCharacter.LFunction χ β ≠ 0) →
      ∀ y : ℝ, 2 ≤ y → ‖Geta χ y‖ / y ≤ thinBound c1 C1 lam cstar y

/-- `Prop53Input` is `Prop53At` for every `c_*` with the same constants. -/
theorem prop53At_of_prop53Input {c1 C1 : ℝ} (h : Prop53Input c1 C1) (cstar : ℝ)
    (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 2) : Prop53At cstar c1 C1 :=
  ⟨h.1, h.2.1, h.2.2.1, fun N _ χ hN hχ lam hlam hz y hy =>
    h.2.2.2 N χ hN hχ lam cstar hlam hcs hcs' hz y hy⟩

/-- `Prop53At` survives a decrease of `c₁` and an increase of `C₁`. -/
theorem prop53At_mono {cstar c1 C1 c1' C1' : ℝ} (h : Prop53At cstar c1 C1) (hc1' : 0 < c1')
    (hcc : c1' ≤ c1) (hCC : C1 ≤ C1') : Prop53At cstar c1' C1' := by
  obtain ⟨_, hc1h, hC1, h53⟩ := h
  refine ⟨hc1', hcc.trans hc1h, hC1.trans hCC, ?_⟩
  intro N _ χ hN hχ lam hlam hz y hy
  exact (h53 N χ hN hχ lam hlam hz y hy).trans
    (thinBound_mono hc1' hcc (by linarith) hCC ((le_max_left _ _).trans hlam) hy)

/-- The upstream function `Gchi` is `Geta`. -/
theorem Gchi_eq_Geta {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (y : ℝ) :
    Formalism.LFunctionChainParameters.LBr2.Gchi χ y = Geta χ y := rfl

/-- A character with `χ² = 1` has real values. -/
lemma isRealChar_of_sq_eq_one {N : ℕ} (χ : DirichletCharacter ℂ N) (h : χ ^ 2 = 1) :
    IsRealChar χ := by
  intro a
  have h1 : (χ a) ^ 2 = (1 : DirichletCharacter ℂ N) a := by
    rw [← h]; exact (MulChar.pow_apply' χ two_ne_zero a).symm
  by_cases ha : IsUnit a
  · rw [MulChar.one_apply ha] at h1
    have h2 : χ a * χ a = 1 := by rw [← sq]; exact h1
    rcases mul_self_eq_one_iff.1 h2 with h3 | h3 <;> simp [h3]
  · rw [MulChar.map_nonunit χ ha]; simp

/-- No zero in the region `InRegion c₁ N`, for a character that is not real or has no real zero in
`(1 - c_*, 1)`, when `c₁` is at most the constant `c₀` of the zero-free region and at most
`c_*/2`. -/
lemma excZeros_empty {c₀ : ℝ}
    (hZ : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      InRegion c₀ q s → IsLZero χ s → χ ^ 2 = 1 ∧ χ ≠ 1 ∧ s.im = 0 ∧
        deriv (DirichletCharacter.LFunction χ) s ≠ 0 ∧
        ∀ (χ' : DirichletCharacter ℂ q) (s' : ℂ), InRegion c₀ q s' → IsLZero χ' s' →
          χ' = χ ∧ s' = s)
    {cstar c₁ : ℝ} (hc₁ : 0 < c₁) (hc₁₀ : c₁ ≤ c₀) (hc₁s : c₁ ≤ cstar / 2)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hz : ¬ IsRealChar χ ∨ ∀ β : ℝ, 1 - cstar < β → β < 1 →
      DirichletCharacter.LFunction χ β ≠ 0) :
    ExcZeros c₁ χ ∅ := by
  refine ⟨by simp, by simp, fun s hs hL => ?_⟩
  exfalso
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have harg : (2 : ℝ) ≤ (N : ℝ) * (|s.im| + 2) := by
    have := abs_nonneg s.im
    nlinarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog : Real.log 2 ≤ Real.log ((N : ℝ) * (|s.im| + 2)) :=
    Real.log_le_log (by norm_num) harg
  have hlogpos : 0 < Real.log ((N : ℝ) * (|s.im| + 2)) := by linarith
  have hs₀ : InRegion c₀ N s := by
    unfold InRegion at hs ⊢
    have := div_le_div_of_nonneg_right hc₁₀ hlogpos.le
    linarith
  obtain ⟨hsq, _, him, _, _⟩ := hZ N χ s hs₀ hL
  have hreal : IsRealChar χ := isRealChar_of_sq_eq_one χ hsq
  rcases hz with hz | hz
  · exact hz hreal
  have hsre : s = ((s.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  have hβ1 : 1 - cstar < s.re := by
    unfold InRegion at hs
    have h1 : c₁ / Real.log ((N : ℝ) * (|s.im| + 2)) ≤ c₁ / (1 / 2) :=
      div_le_div_of_nonneg_left hc₁.le (by norm_num) (by linarith)
    have h2 : c₁ / (1 / 2) = 2 * c₁ := by ring
    have h3 : c₁ / Real.log ((N : ℝ) * (|s.im| + 2)) < cstar := by
      rcases eq_or_lt_of_le h1 with h4 | h4
      · -- equality forces `log(...) = 1/2`, impossible
        have h5 : c₁ / Real.log ((N : ℝ) * (|s.im| + 2)) < c₁ / (1 / 2) :=
          div_lt_div_of_pos_left hc₁ (by norm_num) (by linarith)
        linarith
      · linarith
    linarith
  by_cases hlt : s.re < 1
  · have := hz s.re hβ1 hlt
    rw [← hsre] at this
    exact this hL.2
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hL.1 (not_lt.1 hlt) hL.2

/-- The analytic step from the upstream bound to the shape of `thinBound`. Here `s = √(log y)`,
`M0 = log q + 2 ≤ 3λ`, and `a = c₁/16`. -/
lemma smooth_bound_aux {a lam M0 s : ℝ} (ha : 0 < a) (hlam : 1 ≤ lam) (hM0 : 0 < M0)
    (hM : M0 ≤ 3 * lam) (hs : 0 ≤ s) :
    (M0 + s + s ^ 2) ^ 3 * Real.exp (-a * s ^ 2 / (M0 + s)) ≤
      lam ^ 3 * ((4 + 72 / a) ^ 3 * Real.exp (-(a / 12) * s ^ 2 / lam) +
        27 * (1 + 24 / a) ^ 6 * Real.exp (-(a / 4) * s)) := by
  have hlam0 : 0 < lam := by linarith
  have hMs : 0 < M0 + s := by linarith
  set u := s ^ 2 / lam with hu
  have hu0 : 0 ≤ u := by positivity
  have hulam : lam * u = s ^ 2 := by rw [hu]; field_simp
  -- the polynomial factor, two ways
  have hbase0 : 0 ≤ M0 + s + s ^ 2 := by positivity
  have hP1 : (M0 + s + s ^ 2) ^ 3 ≤ lam ^ 3 * (4 + 2 * u) ^ 3 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ hbase0 ?_ 3
    have : lam * (4 + 2 * u) = 4 * lam + 2 * s ^ 2 := by rw [mul_add, ← hulam]; ring
    rw [this]
    nlinarith [sq_nonneg (s - 1)]
  have hP2 : (M0 + s + s ^ 2) ^ 3 ≤ 27 * lam ^ 3 * (1 + s) ^ 6 := by
    have h1 : M0 + s + s ^ 2 ≤ 3 * lam * (1 + s) ^ 2 := by nlinarith [sq_nonneg s]
    calc (M0 + s + s ^ 2) ^ 3 ≤ (3 * lam * (1 + s) ^ 2) ^ 3 := pow_le_pow_left₀ hbase0 h1 3
      _ = 27 * lam ^ 3 * (1 + s) ^ 6 := by ring
  -- the exponential, split
  have hE : Real.exp (-a * s ^ 2 / (M0 + s)) ≤
      Real.exp (-(a * u / 6)) + Real.exp (-(a * s / 2)) := by
    by_cases hcase : s ≤ 3 * lam
    · have h1 : Real.exp (-a * s ^ 2 / (M0 + s)) ≤ Real.exp (-(a * u / 6)) := by
        apply Real.exp_le_exp.2
        have h2 : a * u / 6 = a * s ^ 2 / (6 * lam) := by rw [hu]; field_simp
        rw [h2, neg_mul, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) hMs (by linarith)
      linarith [Real.exp_pos (-(a * s / 2))]
    · rw [not_le] at hcase
      have hs0 : 0 < s := by linarith
      have h1 : Real.exp (-a * s ^ 2 / (M0 + s)) ≤ Real.exp (-(a * s / 2)) := by
        apply Real.exp_le_exp.2
        have h2 : a * s / 2 = a * s ^ 2 / (2 * s) := by field_simp
        rw [h2, neg_mul, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) hMs (by linarith)
      linarith [Real.exp_pos (-(a * u / 6))]
  -- absorbing the polynomial factor
  have hK1 : (4 + 2 * u) ^ 3 * Real.exp (-(a * u / 6)) ≤
      (4 + 72 / a) ^ 3 * Real.exp (-(a * u / 12)) := by
    have h1 : 4 + 2 * u ≤ (4 + 72 / a) * (1 + a * u / 36) := by
      have h2 : (4 + 72 / a) * (1 + a * u / 36) = 4 + 72 / a + a * u / 9 + 2 * u := by
        field_simp; ring
      rw [h2]
      have : 0 ≤ 72 / a + a * u / 9 := by positivity
      linarith
    have h3 : (1 + a * u / 36) ^ 3 ≤ Real.exp (a * u / 12) := by
      have h4 : 1 + a * u / 36 ≤ Real.exp (a * u / 36) := by
        have := Real.add_one_le_exp (a * u / 36); linarith
      calc (1 + a * u / 36) ^ 3 ≤ Real.exp (a * u / 36) ^ 3 :=
            pow_le_pow_left₀ (by positivity) h4 3
        _ = Real.exp (a * u / 12) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have h5 : (4 + 2 * u) ^ 3 ≤ (4 + 72 / a) ^ 3 * Real.exp (a * u / 12) := by
      calc (4 + 2 * u) ^ 3 ≤ ((4 + 72 / a) * (1 + a * u / 36)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) h1 3
        _ = (4 + 72 / a) ^ 3 * (1 + a * u / 36) ^ 3 := mul_pow _ _ _
        _ ≤ (4 + 72 / a) ^ 3 * Real.exp (a * u / 12) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    calc (4 + 2 * u) ^ 3 * Real.exp (-(a * u / 6))
        ≤ (4 + 72 / a) ^ 3 * Real.exp (a * u / 12) * Real.exp (-(a * u / 6)) :=
          mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ = (4 + 72 / a) ^ 3 * Real.exp (-(a * u / 12)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hK2 : (1 + s) ^ 6 * Real.exp (-(a * s / 2)) ≤
      (1 + 24 / a) ^ 6 * Real.exp (-(a * s / 4)) := by
    have h1 : 1 + s ≤ (1 + 24 / a) * (1 + a * s / 24) := by
      have h2 : (1 + 24 / a) * (1 + a * s / 24) = 1 + 24 / a + a * s / 24 + s := by
        field_simp; ring
      rw [h2]
      have : 0 ≤ 24 / a + a * s / 24 := by positivity
      linarith
    have h3 : (1 + a * s / 24) ^ 6 ≤ Real.exp (a * s / 4) := by
      have h4 : 1 + a * s / 24 ≤ Real.exp (a * s / 24) := by
        have := Real.add_one_le_exp (a * s / 24); linarith
      calc (1 + a * s / 24) ^ 6 ≤ Real.exp (a * s / 24) ^ 6 :=
            pow_le_pow_left₀ (by positivity) h4 6
        _ = Real.exp (a * s / 4) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have h5 : (1 + s) ^ 6 ≤ (1 + 24 / a) ^ 6 * Real.exp (a * s / 4) := by
      calc (1 + s) ^ 6 ≤ ((1 + 24 / a) * (1 + a * s / 24)) ^ 6 :=
            pow_le_pow_left₀ (by positivity) h1 6
        _ = (1 + 24 / a) ^ 6 * (1 + a * s / 24) ^ 6 := mul_pow _ _ _
        _ ≤ (1 + 24 / a) ^ 6 * Real.exp (a * s / 4) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    calc (1 + s) ^ 6 * Real.exp (-(a * s / 2))
        ≤ (1 + 24 / a) ^ 6 * Real.exp (a * s / 4) * Real.exp (-(a * s / 2)) :=
          mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ = (1 + 24 / a) ^ 6 * Real.exp (-(a * s / 4)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hP0 : 0 ≤ (M0 + s + s ^ 2) ^ 3 := by positivity
  have e1 : Real.exp (-(a / 12) * s ^ 2 / lam) = Real.exp (-(a * u / 12)) := by
    congr 1; rw [hu]; ring
  have e2 : Real.exp (-(a / 4) * s) = Real.exp (-(a * s / 4)) := by congr 1; ring
  rw [e1, e2]
  have hl3 : 0 ≤ lam ^ 3 := by positivity
  calc (M0 + s + s ^ 2) ^ 3 * Real.exp (-a * s ^ 2 / (M0 + s))
      ≤ (M0 + s + s ^ 2) ^ 3 * (Real.exp (-(a * u / 6)) + Real.exp (-(a * s / 2))) :=
        mul_le_mul_of_nonneg_left hE hP0
    _ = (M0 + s + s ^ 2) ^ 3 * Real.exp (-(a * u / 6)) +
          (M0 + s + s ^ 2) ^ 3 * Real.exp (-(a * s / 2)) := mul_add _ _ _
    _ ≤ lam ^ 3 * (4 + 2 * u) ^ 3 * Real.exp (-(a * u / 6)) +
          27 * lam ^ 3 * (1 + s) ^ 6 * Real.exp (-(a * s / 2)) :=
        add_le_add (mul_le_mul_of_nonneg_right hP1 (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_right hP2 (Real.exp_pos _).le)
    _ = lam ^ 3 * ((4 + 2 * u) ^ 3 * Real.exp (-(a * u / 6))) +
          27 * lam ^ 3 * ((1 + s) ^ 6 * Real.exp (-(a * s / 2))) := by ring
    _ ≤ lam ^ 3 * ((4 + 72 / a) ^ 3 * Real.exp (-(a * u / 12))) +
          27 * lam ^ 3 * ((1 + 24 / a) ^ 6 * Real.exp (-(a * s / 4))) :=
        add_le_add (mul_le_mul_of_nonneg_left hK1 hl3)
          (mul_le_mul_of_nonneg_left hK2 (by positivity))
    _ = lam ^ 3 * ((4 + 72 / a) ^ 3 * Real.exp (-(a * u / 12)) +
          27 * (1 + 24 / a) ^ 6 * Real.exp (-(a * s / 4))) := by ring

/-- The comparison with `thinBound`, for real numbers. Here `s² = L = log y`. -/
lemma thin_from_smooth {a A K1 K2 c1 C1 lam cstar L s : ℝ} (hA : 0 ≤ A)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hc1 : 0 < c1) (hc1a : c1 ≤ a / 6) (hc1h : c1 ≤ 1 / 2)
    (hAK : A * (K1 + K2) ≤ C1) (hC1 : 1 ≤ C1) (hlam1 : 1 ≤ lam) (hcs : 0 < cstar)
    (hs : 0 ≤ s) (hsL : s ^ 2 = L) :
    A * (lam ^ 3 * (K1 * Real.exp (-(a / 12) * s ^ 2 / lam) + K2 * Real.exp (-(a / 4) * s))) ≤
      2 * Real.exp (-cstar * L) / cstar + C1 * lam ^ 4 *
        (2 * lam / c1 * Real.exp (-c1 * L / (2 * lam)) +
          8 / c1 ^ 2 * (1 + c1 * s / 2) * Real.exp (-c1 * s / 2)) := by
  have hlam0 : 0 < lam := by linarith
  have hL : 0 ≤ L := by rw [← hsL]; positivity
  obtain ⟨F1, hF1⟩ : ∃ F1 : ℝ, F1 = Real.exp (-c1 * L / (2 * lam)) := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F2 : ℝ, F2 = Real.exp (-c1 * s / 2) := ⟨_, rfl⟩
  obtain ⟨E1, hE1def⟩ : ∃ E1 : ℝ, E1 = Real.exp (-(a / 12) * s ^ 2 / lam) := ⟨_, rfl⟩
  obtain ⟨E2, hE2def⟩ : ∃ E2 : ℝ, E2 = Real.exp (-(a / 4) * s) := ⟨_, rfl⟩
  have hF1pos : 0 < F1 := hF1 ▸ Real.exp_pos _
  have hF2pos : 0 < F2 := hF2 ▸ Real.exp_pos _
  have hE1 : E1 ≤ F1 := by
    rw [hE1def, hF1]
    apply Real.exp_le_exp.2
    rw [hsL]
    have h2 : -c1 * L / (2 * lam) = -(c1 / 2) * (L / lam) := by field_simp
    have h3 : -(a / 12) * L / lam = -(a / 12) * (L / lam) := by ring
    rw [h2, h3]
    have h4 : 0 ≤ L / lam := div_nonneg hL hlam0.le
    nlinarith
  have hE2 : E2 ≤ F2 := by
    rw [hE2def, hF2]
    apply Real.exp_le_exp.2
    nlinarith
  rw [← hF1, ← hF2, ← hE1def, ← hE2def]
  have h5 : K1 * E1 + K2 * E2 ≤ (K1 + K2) * (F1 + F2) := by
    have h6 := mul_le_mul_of_nonneg_left hE1 hK1
    have h7 := mul_le_mul_of_nonneg_left hE2 hK2
    have h8 : 0 ≤ K1 * F2 := mul_nonneg hK1 hF2pos.le
    have h9 : 0 ≤ K2 * F1 := mul_nonneg hK2 hF1pos.le
    nlinarith
  have hl3 : 0 ≤ lam ^ 3 := by positivity
  have hFF : 0 ≤ F1 + F2 := by linarith
  have step1 : A * (lam ^ 3 * (K1 * E1 + K2 * E2)) ≤ C1 * lam ^ 3 * (F1 + F2) := by
    calc A * (lam ^ 3 * (K1 * E1 + K2 * E2))
        ≤ A * (lam ^ 3 * ((K1 + K2) * (F1 + F2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hl3) hA
      _ = A * (K1 + K2) * (lam ^ 3 * (F1 + F2)) := by ring
      _ ≤ C1 * (lam ^ 3 * (F1 + F2)) :=
          mul_le_mul_of_nonneg_right hAK (mul_nonneg hl3 hFF)
      _ = C1 * lam ^ 3 * (F1 + F2) := by ring
  have h10 : lam ^ 3 ≤ lam ^ 4 := pow_le_pow_right₀ hlam1 (by norm_num)
  have h11 : (1 : ℝ) ≤ 2 * lam / c1 := by
    rw [le_div_iff₀ hc1]; linarith
  have h12 : (1 : ℝ) ≤ 8 / c1 ^ 2 * (1 + c1 * s / 2) := by
    have h13 : (1 : ℝ) ≤ 8 / c1 ^ 2 := by
      rw [le_div_iff₀ (pow_pos hc1 2)]; nlinarith
    have h14 : (1 : ℝ) ≤ 1 + c1 * s / 2 := by
      have := mul_nonneg hc1.le hs; linarith
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ 8 / c1 ^ 2 * (1 + c1 * s / 2) := mul_le_mul h13 h14 zero_le_one (by positivity)
  have h15 : F1 + F2 ≤ 2 * lam / c1 * F1 + 8 / c1 ^ 2 * (1 + c1 * s / 2) * F2 := by
    have := mul_le_mul_of_nonneg_right h11 hF1pos.le
    have := mul_le_mul_of_nonneg_right h12 hF2pos.le
    linarith
  have hC10 : 0 ≤ C1 := by linarith
  have h16 : 0 ≤ 2 * Real.exp (-cstar * L) / cstar := by positivity
  have step2 : C1 * lam ^ 3 * (F1 + F2) ≤
      C1 * lam ^ 4 * (2 * lam / c1 * F1 + 8 / c1 ^ 2 * (1 + c1 * s / 2) * F2) := by
    calc C1 * lam ^ 3 * (F1 + F2) ≤ C1 * lam ^ 4 * (F1 + F2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h10 hC10) hFF
      _ ≤ C1 * lam ^ 4 * (2 * lam / c1 * F1 + 8 / c1 ^ 2 * (1 + c1 * s / 2) * F2) :=
          mul_le_mul_of_nonneg_left h15 (by positivity)
  linarith

/-- Proposition 5.3 of the long manuscript for one `c_*`, with constants that depend on `c_*`.
Sources: `zFRDirichlet` and `smooth_weight_general` at `40e56bab`. -/
theorem prop53At (cstar : ℝ) (hcs : 0 < cstar) (_hcs' : cstar ≤ 1 / 2) :
    ∃ c1 C1 : ℝ, Prop53At cstar c1 C1 := by
  obtain ⟨c₀, hc₀, hZ⟩ := zFRDirichlet
  obtain ⟨c₁, hc₁def⟩ : ∃ c₁ : ℝ, c₁ = min (min c₀ (1 / 20)) (cstar / 2) := ⟨_, rfl⟩
  have hc₁ : 0 < c₁ := hc₁def ▸ lt_min (lt_min hc₀ (by norm_num)) (by linarith)
  have hc₁₀ : c₁ ≤ c₀ := hc₁def ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hc₁20 : c₁ ≤ 1 / 20 := hc₁def ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hc₁s : c₁ ≤ cstar / 2 := hc₁def ▸ min_le_right _ _
  obtain ⟨A, hA, hS⟩ := Formalism.LFunctionChainParameters.LBr2.smoothGen_closed c₁ hc₁ hc₁20
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = c₁ / 16 := ⟨_, rfl⟩
  have ha : 0 < a := by rw [hadef]; positivity
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℝ, K1 = (4 + 72 / a) ^ 3 := ⟨_, rfl⟩
  obtain ⟨K2, hK2def⟩ : ∃ K2 : ℝ, K2 = 27 * (1 + 24 / a) ^ 6 := ⟨_, rfl⟩
  have hK1 : 0 ≤ K1 := by rw [hK1def]; positivity
  have hK2 : 0 ≤ K2 := by rw [hK2def]; positivity
  obtain ⟨c1, hc1def⟩ : ∃ c1 : ℝ, c1 = min (a / 6) (1 / 2) := ⟨_, rfl⟩
  obtain ⟨C1, hC1def⟩ : ∃ C1 : ℝ, C1 = max 1 (A * (K1 + K2)) := ⟨_, rfl⟩
  have hc1 : 0 < c1 := hc1def ▸ lt_min (by positivity) (by norm_num)
  have hc1a : c1 ≤ a / 6 := hc1def ▸ min_le_left _ _
  have hc1h : c1 ≤ 1 / 2 := hc1def ▸ min_le_right _ _
  have hC1 : 1 ≤ C1 := hC1def ▸ le_max_left _ _
  have hAK : A * (K1 + K2) ≤ C1 := hC1def ▸ le_max_right _ _
  refine ⟨c1, C1, hc1, hc1h, hC1, ?_⟩
  intro N _ χ hN hχ lam hlam hz y hy
  have hχ1 : χ ≠ 1 := prim_ne_one χ hχ hN
  have hE : ExcZeros c₁ χ ∅ := excZeros_empty hZ hc₁ hc₁₀ hc₁s χ hz
  have hb := hS N χ hχ1 hE y hy
  rw [Gchi_eq_Geta] at hb
  have hy0 : 0 < y := by linarith
  have hL : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt (Real.log y) := ⟨_, rfl⟩
  have hs : 0 ≤ s := hsdef ▸ Real.sqrt_nonneg _
  have hsL : s ^ 2 = Real.log y := by rw [hsdef]; exact Real.sq_sqrt hL
  have hlam1 : 1 ≤ lam := (le_max_left _ _).trans hlam
  have hlogN : Real.log N ≤ lam := (le_max_right _ _).trans hlam
  have hlogN0 : 0 ≤ Real.log N := by
    apply Real.log_nonneg
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hM0 : 0 < Real.log N + 2 := by linarith
  have hM : Real.log N + 2 ≤ 3 * lam := by linarith
  have haux := smooth_bound_aux (a := a) ha hlam1 hM0 hM hs
  rw [← hK1def] at haux
  have haux' : (Real.log N + 2 + s + s ^ 2) ^ 3 * Real.exp (-a * s ^ 2 / (Real.log N + 2 + s)) ≤
      lam ^ 3 * (K1 * Real.exp (-(a / 12) * s ^ 2 / lam) + K2 * Real.exp (-(a / 4) * s)) := by
    rw [hK2def]; exact haux
  rw [← hsdef] at hb
  have h1 : ‖Geta χ y‖ / y ≤
      A * ((Real.log N + 2 + s + s ^ 2) ^ 3 * Real.exp (-a * s ^ 2 / (Real.log N + 2 + s))) := by
    rw [div_le_iff₀ hy0, hsL]
    have e : A * ((Real.log N + 2 + s + Real.log y) ^ 3 *
        Real.exp (-a * Real.log y / (Real.log N + 2 + s))) * y =
        A * y * (Real.log N + 2 + s + Real.log y) ^ 3 *
          Real.exp (-(c₁ / 16) * Real.log y / (Real.log N + 2 + s)) := by
      rw [hadef]; ring
    rw [e]
    exact hb
  have h2 := thin_from_smooth (a := a) (L := Real.log y) hA hK1 hK2 hc1 hc1a hc1h hAK hC1 hlam1
    hcs hs hsL
  unfold thinBound
  rw [← hsdef]
  exact h1.trans ((mul_le_mul_of_nonneg_left haux' hA).trans h2)

section FieldWindow
open Real Filter DirichletCharacter

/-- `prop:field-window` from the two inputs `Stage1Input` and `Stage2Input`. The proof is the
proof of `field_window_of_inputs`, with `c_* = min(1/400, c₈)` fixed before the constants of
Proposition 5.3 are chosen, so that `prop53At` and `trivialDecayInput_of_small` supply the other
two inputs. -/
theorem field_window_of_stage_inputs (ε J : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 52) (_hJ : 1 < J)
    (hS1 : Stage1Input ε J) (hS2 : Stage2Input ε J) :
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
  obtain ⟨q, hq, hq8, hqlo, hqhi, hqwin, hRZ1⟩ := hS1 U hUY1
  obtain ⟨d, hd, hd16, hqd, hdlo, hdhi, hdwin, hRZ2⟩ := hS2 U hUY2 q hq hq8 hqlo hqhi
  have hPU : 0 < U ^ (ε / 5) := Real.rpow_pos_of_pos hU0 _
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

end FieldWindow

end JustRH
