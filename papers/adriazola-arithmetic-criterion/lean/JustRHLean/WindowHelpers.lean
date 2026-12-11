import JustRHLean.PrimeSum

/-!
# Elementary inputs for the window criterion
-/

noncomputable section

namespace JustRH

open Set Real Filter

/-- The logarithmic kernel controlling the two exponential tails. -/
noncomputable def windowI (t : ℝ) : ℝ := t - 1 - Real.log t

lemma windowI_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ windowI t := by
  have h := Real.log_le_sub_one_of_pos ht
  dsimp [windowI]
  linarith

lemma windowI_pos {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) : 0 < windowI t := by
  have h := Real.log_lt_sub_one_of_pos ht ht1
  dsimp [windowI]
  linarith

lemma windowI_eq_zero_iff {t : ℝ} (ht : 0 < t) : windowI t = 0 ↔ t = 1 := by
  constructor
  · intro h
    by_contra ht1
    exact (windowI_pos ht ht1).ne' h
  · rintro rfl
    simp [windowI]

lemma exists_window_base_point {lam : ℝ} (hlam : 1 < lam) :
    ∃ c₁ c₂ d : ℝ, 1 < c₁ ∧ c₁ < c₂ ∧ c₂ < lam ∧
      1 / c₁ < 1 ∧ 1 < lam / c₂ ∧
      d = min (windowI (1 / c₁)) (windowI (lam / c₂)) ∧ 0 < d := by
  obtain ⟨c₁, h₁c₁, hc₁lam⟩ := exists_between hlam
  obtain ⟨c₂, hc₁c₂, hc₂lam⟩ := exists_between hc₁lam
  have hc₁0 : 0 < c₁ := one_pos.trans h₁c₁
  have hc₂0 : 0 < c₂ := hc₁0.trans hc₁c₂
  have hratio₁ : 1 / c₁ < 1 := (div_lt_iff₀ hc₁0).mpr (by simpa using h₁c₁)
  have hratio₂ : 1 < lam / c₂ := (lt_div_iff₀ hc₂0).mpr (by simpa using hc₂lam)
  refine ⟨c₁, c₂, min (windowI (1 / c₁)) (windowI (lam / c₂)),
    h₁c₁, hc₁c₂, hc₂lam, hratio₁, hratio₂, rfl, ?_⟩
  exact lt_min (windowI_pos (div_pos one_pos hc₁0) hratio₁.ne)
    (windowI_pos (div_pos (zero_lt_one.trans hlam) hc₂0) hratio₂.ne')

lemma dist_real_center_sq (sigma : ℝ) (p : ℂ) :
    dist (sigma : ℂ) p ^ 2 = (sigma - p.re) ^ 2 + p.im ^ 2 := by
  rw [Complex.dist_eq_re_im]
  rw [Real.sq_sqrt (by positivity)]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_sub, neg_sq]

lemma norm_sq_re_add_im (p : ℂ) : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma dist_real_center_eq_iff (sigma : ℝ) (p q : ℂ) :
    dist (sigma : ℂ) p = dist (sigma : ℂ) q ↔
      2 * sigma * (q.re - p.re) = ‖q‖ ^ 2 - ‖p‖ ^ 2 := by
  constructor
  · intro h
    have h₂ := congrArg (fun r : ℝ => r ^ 2) h
    rw [dist_real_center_sq, dist_real_center_sq] at h₂
    rw [norm_sq_re_add_im, norm_sq_re_add_im]
    nlinarith
  · intro h
    have h₂ : dist (sigma : ℂ) p ^ 2 = dist (sigma : ℂ) q ^ 2 := by
      rw [dist_real_center_sq, dist_real_center_sq]
      rw [norm_sq_re_add_im, norm_sq_re_add_im] at h
      nlinarith
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h₂

lemma eq_or_eq_conj_of_dist_real_center_eq {sigma : ℝ} {p q : ℂ}
    (hre : p.re = q.re) (hd : dist (sigma : ℂ) p = dist (sigma : ℂ) q) :
    q = p ∨ q = starRingEnd ℂ p := by
  have h₂ := congrArg (fun r : ℝ => r ^ 2) hd
  rw [dist_real_center_sq, dist_real_center_sq] at h₂
  rw [← hre] at h₂
  have him : q.im ^ 2 = p.im ^ 2 := by nlinarith
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ him with heq | hneg
  · exact Or.inl (Complex.ext hre.symm heq)
  · exact Or.inr (Complex.ext hre.symm (by simp [hneg]))


lemma exists_large_sigma_sq_sub_dist_sq_pos {theta' : ℝ} (rho : ℂ)
    (hθρ : theta' < rho.re) :
    ∃ sigma₀ : ℝ, sigma₀ > 1 ∧ ∀ sigma : ℝ, sigma ≥ sigma₀ →
      0 < (sigma - theta') ^ 2 - dist (sigma : ℂ) rho ^ 2 := by
  let D : ℝ := 2 * (rho.re - theta')
  have hD : 0 < D := by dsimp [D]; linarith
  let sigma₀ : ℝ := max 2 ((1 + ‖rho‖ ^ 2 - theta' ^ 2) / D)
  refine ⟨sigma₀, lt_max_of_lt_left one_lt_two, ?_⟩
  intro sigma hsigma
  have hfrac : (1 + ‖rho‖ ^ 2 - theta' ^ 2) / D ≤ sigma :=
    le_trans (le_max_right _ _) hsigma
  have hmul : 1 + ‖rho‖ ^ 2 - theta' ^ 2 ≤ D * sigma := by
    have h := (div_le_iff₀ hD).mp hfrac
    nlinarith
  have hid : (sigma - theta') ^ 2 - dist (sigma : ℂ) rho ^ 2 =
      D * sigma + theta' ^ 2 - ‖rho‖ ^ 2 := by
    rw [dist_real_center_sq, norm_sq_re_add_im]
    dsimp [D]
    ring
  rw [hid]
  linarith

lemma re_gt_of_dist_real_center_lt {sigma theta' : ℝ} {p : ℂ}
    (hθsigma : theta' < sigma) (hd : dist (sigma : ℂ) p < sigma - theta') :
    theta' < p.re := by
  by_contra hre
  have hpre : p.re ≤ theta' := le_of_not_gt hre
  have h₁ : (sigma - theta') ^ 2 ≤ dist (sigma : ℂ) p ^ 2 := by
    rw [dist_real_center_sq]
    have hsp : sigma - theta' ≤ sigma - p.re := by linarith
    have hs : (sigma - theta') ^ 2 ≤ (sigma - p.re) ^ 2 := by gcongr
    nlinarith [sq_nonneg p.im]
  have h₂ : dist (sigma : ℂ) p ^ 2 < (sigma - theta') ^ 2 :=
    (sq_lt_sq₀ dist_nonneg (sub_pos.mpr hθsigma).le).mpr hd
  linarith

end JustRH
