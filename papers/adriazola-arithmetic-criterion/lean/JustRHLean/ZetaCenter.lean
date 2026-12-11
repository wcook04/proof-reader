import Mathlib

/-!
# JustRH, Section 2: the base point (`thm:nearest-poles`)

`exists_center` chooses a real center `σ` such that the zeros of `ζ` nearest to `σ` are one
conjugate pair `ρ, ρ̄` with `Im ρ > 0`, at distance less than `σ - θ`, and such that a larger disc
around `σ` contains no other zero. It uses that `ζ` has no zero on the real segment `(0, 1)`.
-/

noncomputable section

namespace JustRH

open Set Filter Topology Metric
open scoped ComplexConjugate

lemma norm_real_sub_sq (σ : ℝ) (p : ℂ) : ‖(σ : ℂ) - p‖ ^ 2 = (σ - p.re) ^ 2 + p.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

lemma norm_real_sub_conj (σ : ℝ) (p : ℂ) : ‖(σ : ℂ) - conj p‖ = ‖(σ : ℂ) - p‖ := by
  have h : (σ : ℂ) - conj p = conj ((σ : ℂ) - p) := by simp
  rw [h, Complex.norm_conj]

/-- For two points that are neither equal nor conjugate, at most one real center is at the same
distance from both. -/
lemma bad_center_subsingleton {p q : ℂ} (h1 : q ≠ p) (h2 : q ≠ conj p) :
    {σ : ℝ | ‖(σ : ℂ) - p‖ = ‖(σ : ℂ) - q‖}.Subsingleton := by
  intro σ hσ σ' hσ'
  have a1 : (σ - p.re) ^ 2 + p.im ^ 2 = (σ - q.re) ^ 2 + q.im ^ 2 := by
    rw [← norm_real_sub_sq, ← norm_real_sub_sq, show ‖(σ : ℂ) - p‖ = ‖(σ : ℂ) - q‖ from hσ]
  have a2 : (σ' - p.re) ^ 2 + p.im ^ 2 = (σ' - q.re) ^ 2 + q.im ^ 2 := by
    rw [← norm_real_sub_sq, ← norm_real_sub_sq, show ‖(σ' : ℂ) - p‖ = ‖(σ' : ℂ) - q‖ from hσ']
  by_cases hre : q.re = p.re
  · exfalso
    have him : q.im ^ 2 = p.im ^ 2 := by rw [hre] at a1; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 him with h | h
    · exact h1 (Complex.ext hre h)
    · exact h2 (Complex.ext (by simp [hre]) (by simp [h]))
  · have h3 : (σ - σ') * (q.re - p.re) = 0 := by linear_combination (1 / 2) * a1 - (1 / 2) * a2
    rcases mul_eq_zero.1 h3 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd (sub_eq_zero.1 h) hre

/-- `thm:nearest-poles`, in the form used for `eq:coefficient-poles`. -/
theorem exists_center (H01 : ∀ t : ℝ, 0 < t → t < 1 → riemannZeta t ≠ 0) {θ : ℝ} {ρ₀ : ℂ}
    (hθ0 : 0 ≤ θ) (hzero : riemannZeta ρ₀ = 0) (hre : θ < ρ₀.re) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (σ : ℝ) (ρ : ℂ) (Rs : ℝ), 1 + 1 / δ < σ ∧ riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.re < 1 ∧
      ‖(σ : ℂ) - ρ‖ < σ - θ ∧ ‖(σ : ℂ) - ρ‖ < Rs ∧ Rs ≤ σ ∧
      ∀ z : ℂ, riemannZeta z = 0 → ‖(σ : ℂ) - z‖ < Rs → z = ρ ∨ z = conj ρ := by
  have hre_lt : ∀ z : ℂ, riemannZeta z = 0 → z.re < 1 := by
    intro z hz
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.1 h) hz
  have hβ1 : ρ₀.re < 1 := hre_lt ρ₀ hzero
  have hβθ : 0 < ρ₀.re - θ := sub_pos.2 hre
  have h1δ : 0 < 1 / δ := by positivity
  have hq : 0 ≤ ρ₀.im ^ 2 / (ρ₀.re - θ) := by positivity
  have hn0 : 0 ≤ ‖ρ₀‖ := norm_nonneg _
  set σ₁ : ℝ := 2 + 1 / δ + ‖ρ₀‖ + ρ₀.im ^ 2 / (ρ₀.re - θ) + θ + ρ₀.re with hσ₁
  have hfar : ∀ σ : ℝ, σ₁ ≤ σ → ‖(σ : ℂ) - ρ₀‖ < σ - θ := by
    intro σ hσ
    have hpos : 0 < σ - θ := by linarith
    have hsq : ‖(σ : ℂ) - ρ₀‖ ^ 2 < (σ - θ) ^ 2 := by
      rw [norm_real_sub_sq]
      have h2 : ρ₀.im ^ 2 / (ρ₀.re - θ) < 2 * σ - θ - ρ₀.re := by linarith
      have h3 : ρ₀.im ^ 2 < (2 * σ - θ - ρ₀.re) * (ρ₀.re - θ) := by
        rwa [div_lt_iff₀ hβθ] at h2
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hpos.le hsq
  -- the finitely many zeros in a large closed disc
  set S : Set ℂ := closedBall (0 : ℂ) (2 * σ₁ + 2) ∩ riemannZetaZeros with hS
  have hSfin : S.Finite := (isCompact_closedBall (0 : ℂ) _).inter_riemannZetaZeros_finite
  have hρ₀S : ρ₀ ∈ S := by
    refine ⟨?_, hzero⟩
    rw [mem_closedBall, dist_zero_right]; linarith
  -- the centers at which two zeros that are not conjugate are at the same distance
  set B : Set ℝ := ⋃ p ∈ S, ⋃ q ∈ S,
    {σ : ℝ | q ≠ p ∧ q ≠ conj p ∧ ‖(σ : ℂ) - p‖ = ‖(σ : ℂ) - q‖} with hB
  have hBfin : B.Finite := by
    refine hSfin.biUnion fun p _ => hSfin.biUnion fun q _ => Set.Subsingleton.finite ?_
    intro σ hσ σ' hσ'
    exact bad_center_subsingleton hσ.1 hσ.2.1 hσ.2.2 hσ'.2.2
  obtain ⟨σ, hσI, hσB⟩ : ∃ σ ∈ Icc σ₁ (σ₁ + 1), σ ∉ B := by
    have hI : (Icc σ₁ (σ₁ + 1)).Infinite := Icc_infinite (by linarith)
    obtain ⟨σ, hσ⟩ := (hI.diff hBfin).nonempty
    exact ⟨σ, hσ.1, hσ.2⟩
  have hσ1 : σ₁ ≤ σ := hσI.1
  have hσ2 : σ ≤ σ₁ + 1 := hσI.2
  have hσpos : 0 < σ := by linarith
  -- a nearest zero
  obtain ⟨ρ', hρ'Z, hmin⟩ := hSfin.toFinset.exists_min_image (fun z : ℂ => ‖(σ : ℂ) - z‖)
    ⟨ρ₀, hSfin.mem_toFinset.2 hρ₀S⟩
  have hρ'S : ρ' ∈ S := hSfin.mem_toFinset.1 hρ'Z
  have hmin' : ∀ z ∈ S, ‖(σ : ℂ) - ρ'‖ ≤ ‖(σ : ℂ) - z‖ := fun z hz =>
    hmin z (hSfin.mem_toFinset.2 hz)
  have hrθ : ‖(σ : ℂ) - ρ'‖ < σ - θ := (hmin' ρ₀ hρ₀S).trans_lt (hfar σ hσ1)
  have hinS : ∀ z : ℂ, riemannZeta z = 0 → ‖(σ : ℂ) - z‖ < σ → z ∈ S := by
    intro z hz hd
    refine ⟨?_, hz⟩
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖z‖ ≤ ‖(σ : ℂ)‖ + ‖(σ : ℂ) - z‖ := by
      have : z = (σ : ℂ) - ((σ : ℂ) - z) := by ring
      calc ‖z‖ = ‖(σ : ℂ) - ((σ : ℂ) - z)‖ := by rw [← this]
        _ ≤ ‖(σ : ℂ)‖ + ‖(σ : ℂ) - z‖ := norm_sub_le _ _
    have h2 : ‖(σ : ℂ)‖ = σ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσpos]
    linarith
  have hre_gt : ∀ z : ℂ, ‖(σ : ℂ) - z‖ < σ - θ → θ < z.re := by
    intro z hz
    have h1 := Complex.abs_re_le_norm ((σ : ℂ) - z)
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    linarith [le_abs_self (σ - z.re)]
  have hρ'im : ρ'.im ≠ 0 := by
    intro h
    have h1 : θ < ρ'.re := hre_gt ρ' hrθ
    have h2 := hre_lt ρ' hρ'S.2
    have h3 : ρ' = ((ρ'.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
    exact H01 ρ'.re (by linarith) h2 (by rw [← h3]; exact hρ'S.2)
  -- the larger radius
  set T : Finset ℂ := hSfin.toFinset.filter (fun z => z ≠ ρ' ∧ z ≠ conj ρ') with hT
  set V : Finset ℝ := insert σ (T.image fun z : ℂ => ‖(σ : ℂ) - z‖) with hV
  have hVne : V.Nonempty := ⟨σ, Finset.mem_insert_self _ _⟩
  have hVgt : ∀ v ∈ V, ‖(σ : ℂ) - ρ'‖ < v := by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · linarith
    · obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.1 hv
      have hz := Finset.mem_filter.1 hzT
      have hzS : z ∈ S := hSfin.mem_toFinset.1 hz.1
      refine lt_of_le_of_ne (hmin' z hzS) fun heq => hσB ?_
      simp only [hB, mem_iUnion, mem_setOf_eq]
      exact ⟨ρ', hρ'S, z, hzS, hz.2.1, hz.2.2, heq⟩
  set Rs : ℝ := V.min' hVne with hRs
  have hRs1 : ‖(σ : ℂ) - ρ'‖ < Rs := hVgt Rs (Finset.min'_mem V hVne)
  have hRs2 : Rs ≤ σ := Finset.min'_le V σ (Finset.mem_insert_self _ _)
  have hnear : ∀ z : ℂ, riemannZeta z = 0 → ‖(σ : ℂ) - z‖ < Rs → z = ρ' ∨ z = conj ρ' := by
    intro z hz hd
    by_contra hcon
    push_neg at hcon
    have hzS := hinS z hz (hd.trans_le hRs2)
    have hzT : z ∈ T := Finset.mem_filter.2 ⟨hSfin.mem_toFinset.2 hzS, hcon.1, hcon.2⟩
    have := Finset.min'_le V _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hzT))
    linarith
  have hσδ : 1 + 1 / δ < σ := by linarith
  rcases lt_or_gt_of_ne hρ'im with hneg | hpos
  · refine ⟨σ, conj ρ', Rs, hσδ, ?_, ?_, ?_, ?_, ?_, hRs2, ?_⟩
    · rw [riemannZeta_conj, show riemannZeta ρ' = 0 from hρ'S.2, map_zero]
    · simpa using hneg
    · simpa using hre_lt ρ' hρ'S.2
    · rw [norm_real_sub_conj]; exact hrθ
    · rw [norm_real_sub_conj]; exact hRs1
    · intro z hz hd
      rcases hnear z hz hd with h | h
      · right; rw [h, Complex.conj_conj]
      · left; exact h
  · exact ⟨σ, ρ', Rs, hσδ, hρ'S.2, hpos, hre_lt ρ' hρ'S.2, hrθ, hRs1, hRs2, hnear⟩

end JustRH
