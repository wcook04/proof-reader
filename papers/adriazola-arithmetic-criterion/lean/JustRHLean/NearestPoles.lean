import JustRHLean.ZetaCenter

/-!
# Paper 1, Lemma 2.3 (`thm:nearest-poles`) for an abstract set `P`

`nearest_poles` proves Lemma 2.3 as printed. Let `P ⊂ {Re s ≤ 1}` be closed and discrete, stable
under complex conjugation, without a positive real point, and let `ρ₀ ∈ P` with
`Re ρ₀ > θ ≥ 0`. Put `θ' = (θ + Re ρ₀)/2`. Then for arbitrarily large real `σ > 1` the points of
`P` nearest to `σ` are one conjugate pair `ρ, ρ̄` with `Im ρ > 0`, and their common distance `r`
satisfies `σ - 1 < r < σ - θ'`.

`nearest_poles_ratio` is the last sentence of the lemma: the two bounds force `r/(σ - 1) → 1`.
-/

noncomputable section

namespace JustRH

open Set Filter Topology Metric
open scoped ComplexConjugate

/-- Paper 1, Lemma 2.3. The hypothesis `θ < 1` of the printed statement is not used. -/
theorem nearest_poles (P : Set ℂ) (hP1 : ∀ s ∈ P, s.re ≤ 1) (hclosed : IsClosed P)
    (hdisc : DiscreteTopology P) (hconj : ∀ s ∈ P, conj s ∈ P)
    (hpos : ∀ t : ℝ, 0 < t → (t : ℂ) ∉ P)
    {θ : ℝ} {ρ₀ : ℂ} (hθ0 : 0 ≤ θ) (_hθ1 : θ < 1) (hρ₀ : ρ₀ ∈ P) (hre : θ < ρ₀.re) :
    ∀ σ₀ : ℝ, ∃ σ : ℝ, σ₀ < σ ∧ 1 < σ ∧ ∃ ρ ∈ P, 0 < ρ.im ∧
      (∀ s ∈ P, ‖(σ : ℂ) - ρ‖ ≤ ‖(σ : ℂ) - s‖) ∧
      (∀ s ∈ P, ‖(σ : ℂ) - s‖ = ‖(σ : ℂ) - ρ‖ → s = ρ ∨ s = conj ρ) ∧
      σ - 1 < ‖(σ : ℂ) - ρ‖ ∧ ‖(σ : ℂ) - ρ‖ < σ - (θ + ρ₀.re) / 2 := by
  intro σ₀
  set θ' : ℝ := (θ + ρ₀.re) / 2 with hθ'
  have hθ'0 : 0 < θ' := by rw [hθ']; linarith
  have hβθ : 0 < ρ₀.re - θ' := by rw [hθ']; linarith
  have hq : 0 ≤ ρ₀.im ^ 2 / (ρ₀.re - θ') := by positivity
  have hn0 : 0 ≤ ‖ρ₀‖ := norm_nonneg _
  have hβ0 : 0 < ρ₀.re := by linarith
  set σ₁ : ℝ := 2 + |σ₀| + ‖ρ₀‖ + ρ₀.im ^ 2 / (ρ₀.re - θ') + θ' + ρ₀.re with hσ₁
  have hσ₁2 : 2 + |σ₀| ≤ σ₁ := by rw [hσ₁]; linarith
  have hfar : ∀ σ : ℝ, σ₁ ≤ σ → ‖(σ : ℂ) - ρ₀‖ < σ - θ' := by
    intro σ hσ
    have h0 := abs_nonneg σ₀
    have hpos' : 0 < σ - θ' := by linarith
    have hsq : ‖(σ : ℂ) - ρ₀‖ ^ 2 < (σ - θ') ^ 2 := by
      rw [norm_real_sub_sq]
      have h2 : ρ₀.im ^ 2 / (ρ₀.re - θ') < 2 * σ - θ' - ρ₀.re := by linarith
      have h3 : ρ₀.im ^ 2 < (2 * σ - θ' - ρ₀.re) * (ρ₀.re - θ') := by
        rwa [div_lt_iff₀ hβθ] at h2
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hpos'.le hsq
  -- the finitely many points of `P` in a large closed disc
  set S : Set ℂ := closedBall (0 : ℂ) (2 * σ₁ + 2) ∩ P with hS
  have hSfin : S.Finite :=
    ((isCompact_closedBall (0 : ℂ) _).inter_right hclosed).finite
      (isDiscrete_iff_discreteTopology.2 (DiscreteTopology.of_subset hdisc inter_subset_right))
  have hρ₀S : ρ₀ ∈ S := by
    refine ⟨?_, hρ₀⟩
    rw [mem_closedBall, dist_zero_right]
    have h0 := abs_nonneg σ₀
    linarith
  set B : Set ℝ := ⋃ p ∈ S, ⋃ q ∈ S,
    {σ : ℝ | q ≠ p ∧ q ≠ conj p ∧ ‖(σ : ℂ) - p‖ = ‖(σ : ℂ) - q‖} with hB
  have hBfin : B.Finite := by
    refine hSfin.biUnion fun p _ => hSfin.biUnion fun q _ => Set.Subsingleton.finite ?_
    intro σ hσ σ' hσ'
    exact bad_center_subsingleton hσ.1 hσ.2.1 hσ.2.2 hσ'.2.2
  obtain ⟨σ, hσI, hσB⟩ : ∃ σ ∈ Icc σ₁ (σ₁ + 1), σ ∉ B := by
    have hI : (Icc σ₁ (σ₁ + 1)).Infinite := Icc_infinite (by linarith)
    obtain ⟨σ, hσ⟩ := (hI.sdiff hBfin).nonempty
    exact ⟨σ, hσ.1, hσ.2⟩
  have hσ1 : σ₁ ≤ σ := hσI.1
  have hσ2 : σ ≤ σ₁ + 1 := hσI.2
  have hσ0 : σ₀ < σ := by have := le_abs_self σ₀; linarith
  have hσgt1 : 1 < σ := by have := abs_nonneg σ₀; linarith
  have hσpos : 0 < σ := by linarith
  have hnormσ : ‖(σ : ℂ)‖ = σ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσpos]
  -- a nearest point in the disc
  obtain ⟨ρ', hρ'Z, hmin⟩ := hSfin.toFinset.exists_min_image (fun z : ℂ => ‖(σ : ℂ) - z‖)
    ⟨ρ₀, hSfin.mem_toFinset.2 hρ₀S⟩
  have hρ'S : ρ' ∈ S := hSfin.mem_toFinset.1 hρ'Z
  have hmin' : ∀ z ∈ S, ‖(σ : ℂ) - ρ'‖ ≤ ‖(σ : ℂ) - z‖ := fun z hz =>
    hmin z (hSfin.mem_toFinset.2 hz)
  have hrθ : ‖(σ : ℂ) - ρ'‖ < σ - θ' := (hmin' ρ₀ hρ₀S).trans_lt (hfar σ hσ1)
  -- the points of `P` outside the disc are at distance more than `σ`
  have hout : ∀ z ∈ P, z ∉ S → σ < ‖(σ : ℂ) - z‖ := by
    intro z hz hzS
    have h1 : 2 * σ₁ + 2 < ‖z‖ := by
      by_contra hcon
      exact hzS ⟨by rw [mem_closedBall, dist_zero_right]; exact not_lt.1 hcon, hz⟩
    have h2 : ‖z‖ ≤ ‖(σ : ℂ)‖ + ‖(σ : ℂ) - z‖ := by
      have : z = (σ : ℂ) - ((σ : ℂ) - z) := by ring
      calc ‖z‖ = ‖(σ : ℂ) - ((σ : ℂ) - z)‖ := by rw [← this]
        _ ≤ ‖(σ : ℂ)‖ + ‖(σ : ℂ) - z‖ := norm_sub_le _ _
    rw [hnormσ] at h2
    linarith
  have hminP : ∀ z ∈ P, ‖(σ : ℂ) - ρ'‖ ≤ ‖(σ : ℂ) - z‖ := by
    intro z hz
    by_cases hzS : z ∈ S
    · exact hmin' z hzS
    · have := hout z hz hzS
      linarith
  have hre_gt : θ' < ρ'.re := by
    have h1 := Complex.abs_re_le_norm ((σ : ℂ) - ρ')
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    linarith [le_abs_self (σ - ρ'.re)]
  have hρ'im : ρ'.im ≠ 0 := by
    intro h
    have h3 : ρ' = ((ρ'.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
    exact hpos ρ'.re (by linarith) (by rw [← h3]; exact hρ'S.2)
  have huniq : ∀ z ∈ P, ‖(σ : ℂ) - z‖ = ‖(σ : ℂ) - ρ'‖ → z = ρ' ∨ z = conj ρ' := by
    intro z hz heq
    by_contra hcon
    rw [not_or] at hcon
    have hzS : z ∈ S := by
      by_contra hzS
      have := hout z hz hzS
      linarith
    apply hσB
    simp only [hB, mem_iUnion]
    exact ⟨ρ', hρ'S, z, hzS, hcon.1, hcon.2, heq.symm⟩
  have hlow : σ - 1 < ‖(σ : ℂ) - ρ'‖ := by
    have h1 : ρ'.re ≤ 1 := hP1 ρ' hρ'S.2
    have hsq : (σ - 1) ^ 2 < ‖(σ : ℂ) - ρ'‖ ^ 2 := by
      rw [norm_real_sub_sq]
      have h2 : 0 < ρ'.im ^ 2 := by positivity
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  rcases lt_or_gt_of_ne hρ'im with hneg | hpos'
  · refine ⟨σ, hσ0, hσgt1, conj ρ', hconj ρ' hρ'S.2, by simpa using hneg, ?_, ?_, ?_, ?_⟩
    · intro s hs; rw [norm_real_sub_conj]; exact hminP s hs
    · intro s hs heq
      rw [norm_real_sub_conj] at heq
      rcases huniq s hs heq with h | h
      · right; rw [h, Complex.conj_conj]
      · left; exact h
    · rw [norm_real_sub_conj]; exact hlow
    · rw [norm_real_sub_conj]; exact hrθ
  · exact ⟨σ, hσ0, hσgt1, ρ', hρ'S.2, hpos', hminP, huniq, hlow, hrθ⟩

/-- Paper 1, Lemma 2.3, last sentence: the bounds `σ - 1 < r < σ - θ'` give `r/(σ - 1) → 1`. -/
theorem nearest_poles_ratio (θ' : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ₀ : ℝ, ∀ σ r : ℝ, σ₀ ≤ σ → σ - 1 < r → r < σ - θ' → |r / (σ - 1) - 1| < δ := by
  refine ⟨2 + |1 - θ'| / δ, fun σ r hσ h1 h2 => ?_⟩
  have h0 : 0 ≤ |1 - θ'| / δ := by positivity
  have hσ1 : 0 < σ - 1 := by linarith
  have e : r / (σ - 1) - 1 = (r - (σ - 1)) / (σ - 1) := by field_simp
  rw [e, abs_of_pos (div_pos (by linarith) hσ1), div_lt_iff₀ hσ1]
  have h3 : |1 - θ'| < δ * (σ - 1) := by
    have h4 : |1 - θ'| / δ < σ - 1 := by linarith
    rw [div_lt_iff₀ hδ] at h4
    linarith
  have := le_abs_self (1 - θ')
  linarith

/-- The zeros of `ζ` other than the trivial zeros and the point `1` satisfy the hypotheses of
Lemma 2.3, so `nearest_poles` applies to the set `P` used in the proof of Theorem 2.4. Here the
set is the set of all zeros of `ζ`, which has no positive real point by
`riemannZeta_ne_zero_of_real_unit` and the nonvanishing for `Re s ≥ 1`. -/
theorem nearest_poles_zeta_hyp (H01 : ∀ t : ℝ, 0 < t → t < 1 → riemannZeta t ≠ 0) :
    (∀ s ∈ riemannZetaZeros, s.re ≤ 1) ∧ (∀ s ∈ riemannZetaZeros, conj s ∈ riemannZetaZeros) ∧
      (∀ t : ℝ, 0 < t → (t : ℂ) ∉ riemannZetaZeros) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun t ht hmem => ?_⟩
  · by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_le.1 h).le hs
  · change riemannZeta (conj s) = 0
    rw [riemannZeta_conj, show riemannZeta s = 0 from hs, map_zero]
  · by_cases h1 : t < 1
    · exact H01 t ht h1 hmem
    · exact riemannZeta_ne_zero_of_one_le_re (by simpa using not_lt.1 h1) hmem

end JustRH
