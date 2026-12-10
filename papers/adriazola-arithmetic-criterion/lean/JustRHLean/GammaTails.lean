import JustRHLean.WindowHelpers

/-!
# Gamma integrals used by the window exponential tails
-/

noncomputable section

namespace JustRH

open Set Real Filter MeasureTheory

lemma gamma_scaled_integrand (k : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ x in Ioi 0, exp (-b * x) * x ^ k) =
      b ^ (-(k + 1 : ℝ)) * Real.Gamma (k + 1) := by
  let g : ℝ → ℝ := fun x => exp (-x) * x ^ k
  have hg : (∫ x in Ioi 0, g x) = Real.Gamma (k + 1) := by
    have h := Real.Gamma_eq_integral (s := (k : ℝ) + 1) (by positivity)
    have hpow : (k : ℝ) + 1 - 1 = k := by ring
    rw [hpow] at h
    simpa only [g, Real.rpow_natCast] using h.symm
  have hpoint : (fun x : ℝ => exp (-b * x) * x ^ k) = fun x =>
      b ^ (-(k : ℝ)) * g (b * x) := by
    funext x
    dsimp [g]
    rw [mul_pow]
    have hpos : 0 ≤ b := hb.le
    have hbk : b ^ k = b ^ (k : ℝ) := (Real.rpow_natCast b k).symm
    rw [hbk]
    have hcancel : b ^ (-(k : ℝ)) * b ^ (k : ℝ) = 1 := by
      rw [← Real.rpow_add hb]
      simp
    calc
      exp (-b * x) * x ^ k = b ^ (-(k : ℝ)) * b ^ (k : ℝ) * (exp (-b * x) * x ^ k) := by
        rw [hcancel, one_mul]
      _ = b ^ (-(k : ℝ)) * (exp (-(b * x)) * (b ^ (k : ℝ) * x ^ k)) := by ring
  rw [hpoint, integral_const_mul, MeasureTheory.integral_comp_mul_left_Ioi g 0 hb,
    mul_zero, hg]
  simp only [smul_eq_mul, ← Real.rpow_neg_one]
  have hcancel : b ^ (-(k : ℝ)) * b ^ (-1 : ℝ) = b ^ (-(k + 1 : ℝ)) := by
    rw [← Real.rpow_add hb]
    congr 1
    ring
  calc
    b ^ (-(k : ℝ)) * (b ^ (-1 : ℝ) * Real.Gamma (k + 1)) =
        (b ^ (-(k : ℝ)) * b ^ (-1 : ℝ)) * Real.Gamma (k + 1) := by ring
    _ = b ^ (-(k + 1 : ℝ)) * Real.Gamma (k + 1) := by rw [hcancel]

lemma gamma_density_integrand (k : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ x in Ioi 0, exp (-b * x) * x ^ k / k.factorial) =
      b ^ (-(k + 1 : ℝ)) := by
  have h := gamma_scaled_integrand k hb
  have hfact : (k.factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero k)
  rw [Real.Gamma_nat_eq_factorial k] at h
  calc
    (∫ x in Ioi 0, exp (-b * x) * x ^ k / k.factorial) =
        (∫ x in Ioi 0, exp (-b * x) * x ^ k) / k.factorial := by
      simp_rw [div_eq_mul_inv]
      exact MeasureTheory.integral_mul_const _ _
    _ = (b ^ (-(k + 1 : ℝ)) * k.factorial) / k.factorial := by rw [h]
    _ = b ^ (-(k + 1 : ℝ)) := by field_simp


lemma exponential_tail_scalar_of_z {a z : ℝ} (ha : 0 < a) (hz : 0 < z) (n : ℕ) :
    exp ((n : ℝ) * (1 - z)) * (a / z) ^ (-(n : ℝ)) =
      a ^ (-(n : ℝ)) * exp (-(n : ℝ) * windowI z) := by
  rw [Real.div_rpow ha.le hz.le]
  have hpow : a ^ (-(n : ℝ)) / z ^ (-(n : ℝ)) = a ^ (-(n : ℝ)) * z ^ (n : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hz.le, neg_neg]
  rw [hpow, Real.rpow_def_of_pos hz]
  rw [show -(n : ℝ) * windowI z = (n : ℝ) * (1 - z + Real.log z) by
    dsimp [windowI]; ring]
  calc
    exp ((n : ℝ) * (1 - z)) * (a ^ (-(n : ℝ)) * exp (Real.log z * (n : ℝ))) =
        a ^ (-(n : ℝ)) * (exp ((n : ℝ) * (1 - z)) * exp (Real.log z * (n : ℝ))) := by ring
    _ = a ^ (-(n : ℝ)) * exp ((n : ℝ) * (1 - z) + Real.log z * (n : ℝ)) := by rw [← Real.exp_add]
    _ = a ^ (-(n : ℝ)) * exp ((n : ℝ) * (1 - z + Real.log z)) := by
      congr 2
      ring

lemma gamma_density_integrableOn (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => exp (-b * x) * x ^ k / k.factorial) (Ioi 0) := by
  let g : ℝ → ℝ := fun x => exp (-x) * x ^ k / k.factorial
  have hg : IntegrableOn g (Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
    have hdiv := h.div_const (k.factorial : ℝ)
    have hpow : (k : ℝ) + 1 - 1 = k := by ring
    rw [hpow] at hdiv
    dsimp [g]
    change MeasureTheory.Integrable (fun x : ℝ => exp (-x) * x ^ k / k.factorial)
      (volume.restrict (Ioi 0))
    simpa only [Real.rpow_natCast] using hdiv
  have hsub := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff g 0 hb).mpr
    (by simpa only [mul_zero] using hg)
  have hmain : IntegrableOn (fun x : ℝ => b ^ (-(k : ℝ)) * g (b * x)) (Ioi 0) :=
    hsub.const_mul _
  have hbk : b ^ k = b ^ (k : ℝ) := (Real.rpow_natCast b k).symm
  have hcancel : b ^ (-(k : ℝ)) * b ^ (k : ℝ) = 1 := by
    rw [← Real.rpow_add hb]
    simp
  have hpoint : (fun x : ℝ => exp (-b * x) * x ^ k / k.factorial) = fun x =>
      b ^ (-(k : ℝ)) * g (b * x) := by
    funext x
    dsimp [g]
    rw [mul_pow, hbk]
    ring_nf
    simp only [mul_assoc, hcancel, mul_one]
  rw [hpoint]
  exact hmain

end JustRH
