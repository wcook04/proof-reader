import JustRHLean.GammaTails

/-!
# The window exponential-tail inequalities
-/

noncomputable section

namespace JustRH

open Set Real Filter MeasureTheory

/-- The normalized exponential-polynomial density, with `k = n - 1` in the manuscript. -/
noncomputable def density (k : ℕ) (a x : ℝ) : ℝ :=
  exp (-a * x) * x ^ k / k.factorial

lemma density_mul_exp (k : ℕ) (a b x : ℝ) :
    density k a x = exp ((b - a) * x) * density k b x := by
  have hexp : exp (-a * x) = exp ((b - a) * x) * exp (-b * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  dsimp [density]
  rw [hexp]
  ring

lemma density_nonneg {k : ℕ} {a x : ℝ} (hx : 0 ≤ x) : 0 ≤ density k a x := by
  dsimp [density]
  positivity

lemma density_le_scaled_left {k : ℕ} {a b U x : ℝ}
    (hab : a ≤ b) (hx₀ : 0 ≤ x) (hxU : x ≤ U) :
    density k a x ≤ exp ((b - a) * U) * density k b x := by
  rw [density_mul_exp k a b x]
  have hExp : exp ((b - a) * x) ≤ exp ((b - a) * U) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  calc
    exp ((b - a) * x) * density k b x ≤ exp ((b - a) * U) * density k b x := by
      exact mul_le_mul_of_nonneg_right hExp (density_nonneg hx₀)

lemma density_le_scaled_right {k : ℕ} {a b U x : ℝ}
    (hba : b ≤ a) (hUx : U ≤ x) (hx₀ : 0 ≤ x) :
    density k a x ≤ exp ((b - a) * U) * density k b x := by
  rw [density_mul_exp k a b x]
  have hExp : exp ((b - a) * x) ≤ exp ((b - a) * U) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (by linarith) (by linarith)
  calc
    exp ((b - a) * x) * density k b x ≤ exp ((b - a) * U) * density k b x := by
      exact mul_le_mul_of_nonneg_right hExp (density_nonneg hx₀)

lemma exponential_tail_left (n : ℕ) (hn : 0 < n) {a U : ℝ} (ha : 0 < a) (hU : 0 < U)
    (hz : a * U / n ≤ 1) :
    (∫ x in Ioc 0 U, density (n - 1) a x) ≤
      a ^ (-(n : ℝ)) * exp (-(n : ℝ) * windowI (a * U / n)) := by
  let b : ℝ := n / U
  let z : ℝ := a * U / n
  let k : ℕ := n - 1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 < b := div_pos hn0 hU
  have hzpos : 0 < z := div_pos (mul_pos ha hU) hn0
  have hk : (k : ℝ) + 1 = n := by
    dsimp [k]
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn.ne')]
    norm_num
  have hbz : b = a / z := by
    dsimp [b, z]
    field_simp [ha.ne', hU.ne', hn0.ne']
  have hbU : (b - a) * U = (n : ℝ) * (1 - z) := by
    dsimp [b, z]
    field_simp [ha.ne', hU.ne', hn0.ne']
  have hab : a ≤ b := by
    have hzU : a * U ≤ n := by simpa using (div_le_iff₀ hn0).mp hz
    exact (le_div_iff₀ hU).mpr (by simpa [b] using hzU)
  have hfa : IntegrableOn (density k a) (Ioc 0 U) :=
    (gamma_density_integrableOn k ha).mono_set Ioc_subset_Ioi_self
  have hfb : IntegrableOn (fun x => exp ((b - a) * U) * density k b x) (Ioc 0 U) :=
    ((gamma_density_integrableOn k hb).mono_set Ioc_subset_Ioi_self).const_mul _
  have hmain : (∫ x in Ioc 0 U, density k a x) ≤
      exp ((b - a) * U) * ∫ x in Ioc 0 U, density k b x := by
    calc
      (∫ x in Ioc 0 U, density k a x) ≤
          ∫ x in Ioc 0 U, exp ((b - a) * U) * density k b x := by
        exact MeasureTheory.setIntegral_mono_on hfa hfb measurableSet_Ioc
          (fun x hx => density_le_scaled_left hab hx.1.le hx.2)
      _ = exp ((b - a) * U) * ∫ x in Ioc 0 U, density k b x := by
        rw [MeasureTheory.integral_const_mul]
  have hfbIoi : IntegrableOn (density k b) (Ioi 0) := gamma_density_integrableOn k hb
  have hnonneg : 0 ≤ᵐ[(volume.restrict (Ioi (0 : ℝ)))] (density k b) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact density_nonneg hx.le
  have hsubset : (∫ x in Ioc 0 U, density k b x) ≤ ∫ x in Ioi 0, density k b x := by
    apply MeasureTheory.setIntegral_mono_set hfbIoi hnonneg
    exact Ioc_subset_Ioi_self.eventuallySubset
  have hmain' := hmain.trans (mul_le_mul_of_nonneg_left hsubset (Real.exp_pos _).le)
  have hgamma : (∫ x in Ioi 0, density k b x) = b ^ (-(k + 1 : ℝ)) := by
    simpa only [density] using gamma_density_integrand k hb
  rw [hgamma] at hmain'
  have hscalar : exp ((b - a) * U) * b ^ (-(k + 1 : ℝ)) =
      a ^ (-(n : ℝ)) * exp (-(n : ℝ) * windowI z) := by
    rw [hbU, hbz, hk]
    exact exponential_tail_scalar_of_z ha hzpos n
  rw [hscalar] at hmain'
  exact hmain'


lemma exponential_tail_right (n : ℕ) (hn : 0 < n) {a U : ℝ} (ha : 0 < a) (hU : 0 < U)
    (hz : 1 ≤ a * U / n) :
    (∫ x in Ioi U, density (n - 1) a x) ≤
      a ^ (-(n : ℝ)) * exp (-(n : ℝ) * windowI (a * U / n)) := by
  let b : ℝ := n / U
  let z : ℝ := a * U / n
  let k : ℕ := n - 1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 < b := div_pos hn0 hU
  have hzpos : 0 < z := div_pos (mul_pos ha hU) hn0
  have hk : (k : ℝ) + 1 = n := by
    dsimp [k]
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn.ne')]
    norm_num
  have hbz : b = a / z := by
    dsimp [b, z]
    field_simp [ha.ne', hU.ne', hn0.ne']
  have hbU : (b - a) * U = (n : ℝ) * (1 - z) := by
    dsimp [b, z]
    field_simp [ha.ne', hU.ne', hn0.ne']
  have hba : b ≤ a := by
    have hzU : (n : ℝ) ≤ a * U := by simpa using (le_div_iff₀ hn0).mp hz
    exact (div_le_iff₀ hU).mpr (by simpa [b] using hzU)
  have hfa : IntegrableOn (density k a) (Ioi U) :=
    (gamma_density_integrableOn k ha).mono_set (Set.Ioi_subset_Ioi hU.le)
  have hfb : IntegrableOn (fun x => exp ((b - a) * U) * density k b x) (Ioi U) :=
    ((gamma_density_integrableOn k hb).mono_set (Set.Ioi_subset_Ioi hU.le)).const_mul _
  have hmain : (∫ x in Ioi U, density k a x) ≤
      exp ((b - a) * U) * ∫ x in Ioi U, density k b x := by
    calc
      (∫ x in Ioi U, density k a x) ≤
          ∫ x in Ioi U, exp ((b - a) * U) * density k b x := by
        exact MeasureTheory.setIntegral_mono_on hfa hfb measurableSet_Ioi
          (fun x hx => density_le_scaled_right hba (le_of_lt hx) (hU.le.trans (le_of_lt hx)))
      _ = exp ((b - a) * U) * ∫ x in Ioi U, density k b x := by
        rw [MeasureTheory.integral_const_mul]
  have hfbIoi : IntegrableOn (density k b) (Ioi 0) := gamma_density_integrableOn k hb
  have hnonneg : 0 ≤ᵐ[(volume.restrict (Ioi (0 : ℝ)))] (density k b) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact density_nonneg hx.le
  have hsubset : (∫ x in Ioi U, density k b x) ≤ ∫ x in Ioi 0, density k b x := by
    apply MeasureTheory.setIntegral_mono_set hfbIoi hnonneg
    exact (Set.Ioi_subset_Ioi hU.le).eventuallySubset
  have hmain' := hmain.trans (mul_le_mul_of_nonneg_left hsubset (Real.exp_pos _).le)
  have hgamma : (∫ x in Ioi 0, density k b x) = b ^ (-(k + 1 : ℝ)) := by
    simpa only [density] using gamma_density_integrand k hb
  rw [hgamma] at hmain'
  have hscalar : exp ((b - a) * U) * b ^ (-(k + 1 : ℝ)) =
      a ^ (-(n : ℝ)) * exp (-(n : ℝ) * windowI z) := by
    rw [hbU, hbz, hk]
    exact exponential_tail_scalar_of_z ha hzpos n
  rw [hscalar] at hmain'
  exact hmain'


lemma hasDerivAt_windowI {t : ℝ} (ht : 0 < t) :
    HasDerivAt windowI (1 - t⁻¹) t := by
  change HasDerivAt (fun x : ℝ => x - 1 - Real.log x) (1 - t⁻¹) t
  convert ((hasDerivAt_id t).sub_const (1 : ℝ)).sub (Real.hasDerivAt_log ht.ne') using 1
  · funext x
    rfl

lemma windowI_strictAntiOn : StrictAntiOn windowI (Set.Ioo 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · intro x hx
    exact (hasDerivAt_windowI hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_windowI hx.1).deriv]
    have hxi : 1 < x⁻¹ := by
      have hx0 := hx.1
      have hx1 := hx.2
      calc
        1 = (1 : ℝ)⁻¹ := by norm_num
        _ < x⁻¹ := by gcongr
    linarith

lemma windowI_strictMonoOn : StrictMonoOn windowI (Set.Ioi 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 1)
  · intro x hx
    exact (hasDerivAt_windowI (one_pos.trans hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_windowI (one_pos.trans hx)).deriv]
    have hxi : x⁻¹ < 1 := by
      have hx1 : 1 < x := hx
      calc
        x⁻¹ < 1⁻¹ := by gcongr
        _ = 1 := by norm_num
    linarith

end JustRH
