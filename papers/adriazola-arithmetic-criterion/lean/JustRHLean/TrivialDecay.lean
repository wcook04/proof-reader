import JustRHLean.AuxiliaryField
import JustRHLean.SamplingIdentity

/-!
# JustRH §5: the decay of `G`

The paragraph after Proposition 5.3 (`thinprop`) of the manuscript at commit `b50dae1`: the last
identity of Lemma `gchisplit`, `G(y) = -y ∫_y^∞ (ψ(u) - u) u⁻² du`, and the second bound of (C2),
`|ψ(u) - u| ≤ C₁ u exp(-c₁ √(log u))`, give `TrivialDecayInput c₁ C₁`.

Mathlib's `Chebyshev.psi x = ∑_{0 < n ≤ x} Λ(n)` is the manuscript's `Θ(x) = ∑_{n ≤ x} Λ(n)`,
with the same closed endpoint. Mathlib proves `ψ x / x → 1` (`Chebyshev.tendsto_psi_div_atTop`)
but no error term, so the second bound of (C2) enters as the hypothesis `PsiErrorInput`. The
constant `-1 - γ` of `∫_1^∞ (ψ(u) - u) u⁻² du` comes from Mathlib's expansion of `ζ'/ζ` at `1`.
-/

noncomputable section
namespace JustRH
open Real Filter MeasureTheory Set Topology
open scoped Chebyshev

/-- The second bound of (C2) at `b50dae1`: `|Θ(u) - u| ≤ C₁ u exp(-c₁ √(log u))` for `u ≥ 2`. -/
def PsiErrorInput (c1 C1 : ℝ) : Prop :=
  ∀ u : ℝ, 2 ≤ u → |ψ u - u| ≤ C1 * u * Real.exp (-c1 * Real.sqrt (Real.log u))

/-- `g(t) = (2/c²)(1 + c√(log t)) e^{-c√(log t)}`, whose derivative is `-e^{-c√(log t)}/t`. -/
def decayPrim (c t : ℝ) : ℝ :=
  2 / c ^ 2 * (1 + c * √(log t)) * exp (-c * √(log t))

lemma hasDerivAt_decayPrim {c t : ℝ} (hc : 0 < c) (ht : 1 < t) :
    HasDerivAt (decayPrim c) (-(exp (-c * √(log t)) / t)) t := by
  have ht0 : 0 < t := by linarith
  have hl : 0 < log t := Real.log_pos ht
  have hs : HasDerivAt (fun x => √(log x)) (t⁻¹ / (2 * √(log t))) t :=
    (Real.hasDerivAt_log ht0.ne').sqrt hl.ne'
  have hsq : 0 < √(log t) := Real.sqrt_pos.2 hl
  have h1 := ((hs.const_mul c).const_add 1).const_mul (2 / c ^ 2)
  have h2 := (hs.const_mul (-c)).exp
  have h := h1.mul h2
  unfold decayPrim
  convert h using 1
  field_simp
  ring

lemma tendsto_decayPrim {c : ℝ} (hc : 0 < c) : Tendsto (decayPrim c) atTop (nhds 0) := by
  have hs : Tendsto (fun t => c * √(log t)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hc
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hsum := ((h0.add h1).comp hs).const_mul (2 / c ^ 2)
  simp only [pow_zero, one_mul, pow_one, add_zero, mul_zero] at hsum
  refine hsum.congr fun t => ?_
  simp only [Function.comp, decayPrim]
  ring_nf

lemma integrableOn_decay {c a : ℝ} (hc : 0 < c) (ha : 1 < a) :
    IntegrableOn (fun t => exp (-c * √(log t)) / t) (Ioi a) := by
  have := integrableOn_Ioi_deriv_of_nonneg (g := fun t => -decayPrim c t)
    (g' := fun t => exp (-c * √(log t)) / t) (a := a) (l := 0)
    ((hasDerivAt_decayPrim hc ha).neg.continuousAt.continuousWithinAt)
    (fun x hx => by
      have hd := (hasDerivAt_decayPrim hc (ha.trans hx)).neg
      rw [neg_neg] at hd
      exact hd)
    (fun x hx => div_nonneg (exp_pos _).le (by linarith [hx.out]))
    (by simpa using (tendsto_decayPrim hc).neg)
  exact this

lemma integral_decay {c a : ℝ} (hc : 0 < c) (ha : 1 < a) :
    ∫ t in Ioi a, exp (-c * √(log t)) / t = decayPrim c a := by
  have := integral_Ioi_of_hasDerivAt_of_nonneg (g := fun t => -decayPrim c t)
    (g' := fun t => exp (-c * √(log t)) / t) (a := a) (l := 0)
    ((hasDerivAt_decayPrim hc ha).neg.continuousAt.continuousWithinAt)
    (fun x hx => by
      have hd := (hasDerivAt_decayPrim hc (ha.trans hx)).neg
      rw [neg_neg] at hd
      exact hd)
    (fun x hx => div_nonneg (exp_pos _).le (by linarith [hx.out]))
    (by simpa using (tendsto_decayPrim hc).neg)
  rw [this]; ring


/-- The integrand `(ψ(u) - u) / u²` of Lemma `gchisplit`. -/
def psiRem (t : ℝ) : ℝ := (ψ t - t) / t ^ 2

lemma measurable_psiRem : Measurable psiRem :=
  ((Chebyshev.psi_mono.measurable).sub measurable_id).div (measurable_id.pow_const 2)

lemma integrableOn_psiRem_Ioi {c1 C1 a : ℝ} (hc1 : 0 < c1) (h : PsiErrorInput c1 C1)
    (ha : 2 ≤ a) : IntegrableOn psiRem (Ioi a) := by
  refine Integrable.mono' ((integrableOn_decay hc1 (by linarith : (1 : ℝ) < a)).const_mul C1)
    measurable_psiRem.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht2 : 2 ≤ t := ha.trans (le_of_lt ht)
  have ht0 : 0 < t := by linarith
  rw [Real.norm_eq_abs, psiRem, abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2),
    div_le_iff₀ (by positivity)]
  calc |ψ t - t| ≤ C1 * t * Real.exp (-c1 * √(log t)) := h t ht2
    _ = C1 * (Real.exp (-c1 * √(log t)) / t) * t ^ 2 := by field_simp

lemma integrableOn_psiRem_Ioc : IntegrableOn psiRem (Ioc 1 2) := by
  refine Measure.integrableOn_of_bounded (M := ψ 2 + 2) (by simp)
    measurable_psiRem.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
  have ht1 : 1 < t := ht.1
  have hp : ψ t ≤ ψ 2 := Chebyshev.psi_mono ht.2
  have hp0 : 0 ≤ ψ t := Chebyshev.psi_nonneg t
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  rw [Real.norm_eq_abs, psiRem, abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2),
    div_le_iff₀ (by positivity)]
  have : |ψ t - t| ≤ ψ 2 + 2 := by rw [abs_le]; constructor <;> linarith [ht.2]
  nlinarith [Chebyshev.psi_nonneg 2]

lemma integrableOn_psiRem_Ioi_one {c1 C1 : ℝ} (hc1 : 0 < c1) (h : PsiErrorInput c1 C1) :
    IntegrableOn psiRem (Ioi 1) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2)]
  exact integrableOn_psiRem_Ioc.union (integrableOn_psiRem_Ioi hc1 h le_rfl)

lemma integral_psiRem_Ioc : ∫ t in Ioc 1 2, psiRem t = -Real.log 2 := by
  rw [integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (g := fun t => -(1 / t)) (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      rw [psiRem, Chebyshev.psi_eq_zero_of_lt_two ht.2]; field_simp; ring),
    integral_neg, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
    integral_one_div_of_pos (by norm_num) (by norm_num)]
  norm_num

/-! ## The constant `∫_1^∞ (ψ(u) - u) u⁻² du = -1 - γ` -/

open ArithmeticFunction in
lemma psi_eq_sum_Icc_one (t : ℝ) : ψ t = ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, Λ k := by
  rw [show (1 : ℕ) = Order.succ 0 from rfl, Finset.Icc_succ_left_eq_Ioc]; rfl

open ArithmeticFunction in
lemma mellin_psi {s : ℝ} (hs : 1 < s) :
    -(deriv riemannZeta (s : ℂ) / riemannZeta s) =
      ((s * ∫ t in Ioi 1, ψ t * t ^ (-(s + 1)) : ℝ) : ℂ) := by
  have h1 := LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := (s : ℂ)) (by simpa using hs)
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖((Λ k : ℝ) : ℂ)‖) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have hsum : ∑ k ∈ Finset.Icc 1 n, ‖((Λ k : ℝ) : ℂ)‖ = ψ n := by
      rw [psi_eq_sum_Icc_one, Nat.floor_natCast]
      exact Finset.sum_congr rfl fun k _ => by
        rw [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    rw [hsum, Real.rpow_one, Real.norm_of_nonneg (Chebyshev.psi_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
  have h2 := LSeries_eq_mul_integral' (fun n => ((Λ n : ℝ) : ℂ)) zero_le_one
    (s := (s : ℂ)) (by simpa using hs) hO
  rw [← neg_div, ← h1, h2, Complex.ofReal_mul, ← integral_complex_ofReal]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) ≤ t := by linarith [ht.out]
  rw [Complex.ofReal_mul, Complex.ofReal_cpow ht0, psi_eq_sum_Icc_one, Complex.ofReal_sum]
  push_cast
  rfl

lemma rpow_eq_mul {s t : ℝ} (ht : 0 < t) : t * t ^ (-(s + 1)) = t ^ (-s) := by
  rw [show -s = -(s + 1) + 1 by ring, Real.rpow_add_one ht.ne']; ring

lemma integrableOn_psi_mul {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun t => ψ t * t ^ (-(s + 1))) (Ioi 1) := by
  have hg : IntegrableOn (fun t : ℝ => (Real.log 4 + 4) * t ^ (-s)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (a := -s) (by linarith) one_pos).const_mul _
  have hm : Measurable fun t : ℝ => ψ t * t ^ (-(s + 1)) :=
    Chebyshev.psi_mono.measurable.mul (by fun_prop)
  refine Integrable.mono' hg hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := by linarith [ht.out]
  have hr : 0 < t ^ (-(s + 1)) := Real.rpow_pos_of_pos ht0 _
  have hb : ψ t * t ^ (-(s + 1)) ≤ (Real.log 4 + 4) * t ^ (-s) := by
    rw [← rpow_eq_mul (s := s) ht0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self ht0.le) hr.le
  rw [Real.norm_of_nonneg (mul_nonneg (Chebyshev.psi_nonneg t) hr.le)]
  exact hb

lemma integrableOn_id_mul {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun t : ℝ => t * t ^ (-(s + 1))) (Ioi 1) :=
  (integrableOn_Ioi_rpow_of_lt (a := -s) (by linarith) one_pos).congr_fun
    (fun t ht => (rpow_eq_mul (by linarith [ht.out] : (0 : ℝ) < t)).symm) measurableSet_Ioi

lemma integral_id_mul {s : ℝ} (hs : 1 < s) :
    ∫ t in Ioi 1, t * t ^ (-(s + 1)) = 1 / (s - 1) := by
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun t ht => rpow_eq_mul (s := s) (by linarith [ht.out] : (0 : ℝ) < t)),
    integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow,
    show -s + 1 = -(s - 1) by ring, div_neg]
  ring

/-- `F(s) = ∫_1^∞ (ψ(t) - t) t^{-s-1} dt`. -/
def mellinRem (s : ℝ) : ℝ := ∫ t in Ioi 1, (ψ t - t) * t ^ (-(s + 1))

lemma mellinRem_eq {s : ℝ} (hs : 1 < s) :
    ((s * mellinRem s : ℝ) : ℂ) =
      -(deriv riemannZeta (s : ℂ) / riemannZeta s) - ((s : ℂ) - 1)⁻¹ - 1 := by
  have hsplit : mellinRem s = (∫ t in Ioi 1, ψ t * t ^ (-(s + 1))) - 1 / (s - 1) := by
    rw [mellinRem, ← integral_id_mul hs, ← integral_sub (integrableOn_psi_mul hs)
      (integrableOn_id_mul hs)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  have hs1 : (s : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hs.ne'
  rw [mellin_psi hs, hsplit]
  push_cast
  field_simp
  ring

lemma tendsto_zeta_part :
    Tendsto (fun s : ℝ => -(deriv riemannZeta (s : ℂ) / riemannZeta s) - ((s : ℂ) - 1)⁻¹ - 1)
      (𝓝[>] 1) (𝓝 (-(eulerMascheroniConstant : ℂ) - 1)) := by
  have h0 := (Asymptotics.isLittleO_one_iff ℂ).1 log_deriv_riemannZeta_add_inv_sub_sub_isLittleO
  have hmap : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs => ?_⟩
    · have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
      simpa using this
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_one]
      exact ne_of_gt hs
  have h := ((h0.comp hmap).neg.sub_const ((eulerMascheroniConstant : ℂ) + 1))
  simp only [neg_zero, zero_sub] at h
  convert h using 2
  · simp only [Function.comp]; ring
  · ring

lemma tendsto_mellinRem {c1 C1 : ℝ} (hc1 : 0 < c1) (h : PsiErrorInput c1 C1) :
    Tendsto mellinRem (𝓝[>] 1) (𝓝 (∫ t in Ioi 1, psiRem t)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖psiRem t‖)
    (Eventually.of_forall fun s => ((Chebyshev.psi_mono.measurable.sub measurable_id).mul
      (by fun_prop : Measurable fun t : ℝ => t ^ (-(s + 1)))).aestronglyMeasurable) ?_
    (integrableOn_psiRem_Ioi_one hc1 h).norm ?_
  · refine eventually_nhdsWithin_of_forall fun s hs => ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht1 : 1 ≤ t := le_of_lt ht
    have ht0 : 0 < t := by linarith
    have hle : t ^ (-(s + 1)) ≤ t ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hs.out])
    have h2 : t ^ (-(2 : ℝ)) = (t ^ 2)⁻¹ := by
      rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 _).le, psiRem, norm_div,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2), div_eq_mul_inv, ← h2]
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := by linarith [ht.out]
    have hc : ContinuousAt (fun s : ℝ => (ψ t - t) * t ^ (-(s + 1))) 1 :=
      continuousAt_const.mul ((Real.continuousAt_const_rpow ht0.ne').comp
        (by fun_prop : Continuous fun s : ℝ => -(s + 1)).continuousAt)
    have hv : (ψ t - t) * t ^ (-((1 : ℝ) + 1)) = psiRem t := by
      rw [psiRem, show -((1 : ℝ) + 1) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le,
        Real.rpow_natCast, div_eq_mul_inv]
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
    rwa [hv] at this

/-- (C2) together with the expansion of `ζ'/ζ` at `1` gives
`∫_1^∞ (ψ(u) - u) u⁻² du = -1 - γ`. -/
lemma integral_psiRem_Ioi_one {c1 C1 : ℝ} (hc1 : 0 < c1) (h : PsiErrorInput c1 C1) :
    ∫ t in Ioi 1, psiRem t = -1 - eulerMascheroniConstant := by
  set J := ∫ t in Ioi 1, psiRem t
  have hA : Tendsto (fun s : ℝ => ((s * mellinRem s : ℝ) : ℂ)) (𝓝[>] 1) (𝓝 ((1 * J : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      (((tendsto_id.mono_left nhdsWithin_le_nhds)).mul (tendsto_mellinRem hc1 h))
  have hB : Tendsto (fun s : ℝ => ((s * mellinRem s : ℝ) : ℂ)) (𝓝[>] 1)
      (𝓝 (-(eulerMascheroniConstant : ℂ) - 1)) :=
    tendsto_zeta_part.congr' (eventually_nhdsWithin_of_forall fun s hs => (mellinRem_eq hs).symm)
  have := tendsto_nhds_unique hA hB
  rw [one_mul] at this
  have : J = -eulerMascheroniConstant - 1 := by exact_mod_cast this
  linarith

/-! ## `G(y) = -y ∫_y^∞ (ψ(u) - u) u⁻² du` -/

lemma G_two : G 2 = 2 * (1 + eulerMascheroniConstant) - 2 * Real.log 2 := by
  have hf : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hI : Finset.Icc 1 2 = {1, 2} := by decide
  simp only [G, hf, hI]
  rw [Finset.sum_pair (by norm_num)]
  simp [ArithmeticFunction.vonMangoldt_apply_one]
  ring

lemma G_div_sub {y Y : ℝ} (hy : 2 ≤ y) (hyY : y ≤ Y) :
    G Y / Y = G y / y + ∫ t in y..Y, psiRem t := by
  have hy0 : 0 < y := by linarith
  have hY0 : 0 < Y := by linarith
  rw [sampling_identity hy hyY]
  simp only [psiRem]
  field_simp

lemma integral_psiRem_Ioi_two {c1 C1 : ℝ} (hc1 : 0 < c1) (h : PsiErrorInput c1 C1) :
    ∫ t in Ioi 2, psiRem t = -1 - eulerMascheroniConstant + Real.log 2 := by
  have hu := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    integrableOn_psiRem_Ioc (integrableOn_psiRem_Ioi hc1 h le_rfl) (f := psiRem)
  rw [Set.Ioc_union_Ioi_eq_Ioi (by norm_num), integral_psiRem_Ioi_one hc1 h,
    integral_psiRem_Ioc] at hu
  linarith

/-- The boundary limit `G(Y)/Y → 0`. -/
lemma tendsto_G_div {c1 C1 : ℝ} (hc1 : 0 < c1) (h : PsiErrorInput c1 C1) :
    Tendsto (fun Y => G Y / Y) atTop (𝓝 0) := by
  have hI := intervalIntegral_tendsto_integral_Ioi 2 (integrableOn_psiRem_Ioi hc1 h le_rfl)
    tendsto_id
  have hT := hI.const_add (G 2 / 2)
  have h0 : G 2 / 2 + (-1 - eulerMascheroniConstant + Real.log 2) = 0 := by
    rw [G_two]; ring
  rw [integral_psiRem_Ioi_two hc1 h, h0] at hT
  refine hT.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with Y hY
  rw [G_div_sub le_rfl hY]
  rfl

/-- The last identity of Lemma `gchisplit`: `G(y)/y = -∫_y^∞ (ψ(u) - u) u⁻² du` for `y ≥ 2`. -/
lemma G_div_eq {c1 C1 y : ℝ} (hc1 : 0 < c1) (h : PsiErrorInput c1 C1) (hy : 2 ≤ y) :
    G y / y = -∫ t in Ioi y, psiRem t := by
  have hI := intervalIntegral_tendsto_integral_Ioi y (integrableOn_psiRem_Ioi hc1 h hy)
    tendsto_id
  have hT := (tendsto_G_div hc1 h).sub hI
  rw [zero_sub] at hT
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hT
  filter_upwards [eventually_ge_atTop y] with Y hY
  rw [G_div_sub hy hY]
  simp

/-- The paragraph after Proposition 5.3 (`thinprop`) at `b50dae1`: the second bound of (C2)
gives `TrivialDecayInput c₁ C₁`. -/
lemma decay_compare {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    2 / c ^ 2 * (1 + c * r) * Real.exp (-c * r) ≤
      8 / c ^ 2 * (1 + c * r / 2) * Real.exp (-c * r / 2) := by
  have ha : 0 ≤ c * r := by positivity
  have he : Real.exp (-c * r) ≤ Real.exp (-c * r / 2) := Real.exp_le_exp.2 (by nlinarith)
  have hc2 : 0 < 2 / c ^ 2 := by positivity
  calc 2 / c ^ 2 * (1 + c * r) * Real.exp (-c * r)
      ≤ 2 / c ^ 2 * (1 + c * r) * Real.exp (-c * r / 2) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ 8 / c ^ 2 * (1 + c * r / 2) * Real.exp (-c * r / 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        rw [show 8 / c ^ 2 * (1 + c * r / 2) = 2 / c ^ 2 * (4 + 2 * (c * r)) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) hc2.le

/-- The paragraph after Proposition 5.3 (`thinprop`) at `b50dae1`: the second bound of (C2)
gives `TrivialDecayInput c₁ C₁`. -/
theorem trivialDecayInput_of_psiError (c1 C1 : ℝ) (hc1 : 0 < c1) (h : PsiErrorInput c1 C1) :
    TrivialDecayInput c1 C1 := by
  intro y hy
  have hy0 : 0 < y := by linarith
  have hy1 : (1 : ℝ) < y := by linarith
  have hC1 : 0 ≤ C1 := by
    have h2 := (abs_nonneg _).trans (h 2 le_rfl)
    have : 0 < 2 * Real.exp (-c1 * √(Real.log 2)) := by positivity
    nlinarith
  have hbound : |G y| / y ≤ C1 * decayPrim c1 y := by
    calc |G y| / y = ‖∫ t in Ioi y, psiRem t‖ := by
          rw [Real.norm_eq_abs, ← abs_neg (∫ t in Ioi y, psiRem t), ← G_div_eq hc1 h hy, abs_div,
            abs_of_pos hy0]
      _ ≤ ∫ t in Ioi y, C1 * (Real.exp (-c1 * √(Real.log t)) / t) := by
          refine norm_integral_le_of_norm_le ((integrableOn_decay hc1 hy1).const_mul C1) ?_
          refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
          have ht2 : 2 ≤ t := hy.trans (le_of_lt ht)
          have ht0 : 0 < t := by linarith
          rw [Real.norm_eq_abs, psiRem, abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2),
            div_le_iff₀ (by positivity)]
          calc |ψ t - t| ≤ C1 * t * Real.exp (-c1 * √(Real.log t)) := h t ht2
            _ = C1 * (Real.exp (-c1 * √(Real.log t)) / t) * t ^ 2 := by field_simp
      _ = C1 * decayPrim c1 y := by rw [integral_const_mul, integral_decay hc1 hy1]
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (decay_compare hc1 (Real.sqrt_nonneg (Real.log y))) hC1)

end JustRH
