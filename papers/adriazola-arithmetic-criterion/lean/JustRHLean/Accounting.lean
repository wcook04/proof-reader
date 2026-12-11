import Mathlib

noncomputable section

namespace JustRH

/-- The total top weight, $A=\sum_t a_t$. -/
def A {T : Type*} [Fintype T] (a : T → ℝ) : ℝ := ∑ t, a t

/-- The prescribed value of $\log\bar w_j$. -/
def logBarW {Φ : Type*} [Fintype Φ] {m : ℕ}
    (w : Fin m → Φ → ℝ) (j : Fin m) : ℝ :=
  (∑ ρ, Real.log (w j ρ)) / (Fintype.card Φ : ℝ)

/-- The positive geometric mean $\bar w_j$, specified by its logarithm. -/
def barW {Φ : Type*} [Fintype Φ] {m : ℕ}
    (w : Fin m → Φ → ℝ) (j : Fin m) : ℝ :=
  Real.exp (logBarW w j)

/-- The positive number $\Omega$, specified by its logarithm. -/
def Omega (v lam : ℝ) : ℝ :=
  Real.exp (Real.eulerMascheroniConstant + Real.log (Real.pi / v) - lam)

/-- The height main term $H_\Omega$. -/
def HΩ (m : ℕ) {T : Type*} [Fintype T] (a : T → ℝ) (v lam : ℝ) : ℝ :=
  (m : ℝ) * ∑ t, a t * (Real.log (a t / Omega v lam) - 1)

/-- The normalized $d$-weighted mean. -/
def weightedMean {W : Type*} [Fintype W] (d X : W → ℝ) : ℝ :=
  (∑ u, d u * X u) / ∑ u, d u

/-- The main term $\mathcal M$ in `eq:account-main`. -/
def mainTerm {T Φ : Type*} [Fintype T] [Fintype Φ] {m : ℕ}
    (a : T → ℝ) (w : Fin m → Φ → ℝ) (lam : ℝ) : ℝ :=
  ∑ j, ∑ t, a t *
    (Real.log (a t / barW w j) - 1 - Real.eulerMascheroniConstant + lam)

/-- JustRH §3, proposition `prop:accounting`. -/
theorem accounting
    {T Φ W : Type*} [Fintype T] [Nonempty T] [Fintype Φ] [Nonempty Φ]
    [Fintype W] [Nonempty W]
    (m : ℕ) (hm : 0 < m)
    (a : T → ℝ) (ha : ∀ t, 0 < a t)
    (w : Fin m → Φ → ℝ) (hw : ∀ j ρ, 0 < w j ρ)
    (d : W → ℝ) (hd : ∀ u, 0 < d u)
    (v g lam : ℝ) (hv : 0 < v)
    (S Γ L μC : ℝ) (Tu μM μN h E : W → ℝ)
    (hT : ∀ u, 0 < Tu u)
    (e₁ e₂ e₃ e₄ e₅ e₆ e₇ : ℝ)
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃) (he₄ : 0 ≤ e₄)
    (he₅ : 0 ≤ e₅) (he₆ : 0 ≤ e₆) (he₇ : 0 ≤ e₇)
    (hgain : S ≤ Γ + e₁)
    (hsource : ∀ u, μM u + Γ + L - E u ≤ μN u + e₂)
    (hmean : weightedMean d (fun u => μN u - h u) ≤ μC + e₃)
    (hheight : ∀ u,
      μC + h u - L ≤ HΩ m a v lam - A a * Real.log (Tu u) + e₄)
    (hlocal : ∀ u, E u ≤ (m : ℝ) * A a * g + e₅)
    (hprime : ∀ u,
      (∑ j, Real.log (barW w j * v / Real.pi)) + (m : ℝ) * g - e₆
        ≤ Real.log (Tu u))
    (hbase : ∀ u, -e₇ ≤ μM u) :
    S - mainTerm a w lam ≤ e₁ + e₂ + e₃ + e₄ + e₅ + A a * e₆ + e₇ := by
  -- The main-term identity of §3, derived from the definitions.
  have key : HΩ m a v lam - A a * ∑ j, Real.log (barW w j * v / Real.pi)
      = mainTerm a w lam := by
    have hΩ : ∀ t, Real.log (a t / Omega v lam)
        = Real.log (a t) - (Real.eulerMascheroniConstant
            + (Real.log Real.pi - Real.log v) - lam) := by
      intro t
      rw [Omega, Real.log_div (ha t).ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_div Real.pi_pos.ne' hv.ne']
    have hB : ∀ j, Real.log (barW w j * v / Real.pi)
        = logBarW w j + Real.log v - Real.log Real.pi := by
      intro j
      rw [barW, Real.log_div (mul_pos (Real.exp_pos _) hv).ne' Real.pi_pos.ne',
        Real.log_mul (Real.exp_pos _).ne' hv.ne', Real.log_exp]
    have hM : ∀ j t, Real.log (a t / barW w j)
        = Real.log (a t) - logBarW w j := by
      intro j t
      rw [barW, Real.log_div (ha t).ne' (Real.exp_pos _).ne', Real.log_exp]
    simp only [HΩ, A, mainTerm, hΩ, hB, hM]
    have hm' : ∀ x : ℝ, (m : ℝ) * x = ∑ _j : Fin m, x := by
      intro x; simp
    rw [hm', Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    ring
  have hA : 0 < A a := Finset.sum_pos (fun t _ => ha t) Finset.univ_nonempty
  have hD : 0 < ∑ u, d u := Finset.sum_pos (fun u _ => hd u) Finset.univ_nonempty
  -- For each word u, averaging is not yet needed: the seven hypotheses give a
  -- lower bound on μN u - h u by a quantity independent of u.
  have hper : ∀ u, Γ - mainTerm a w lam - (e₂ + e₄ + e₅ + A a * e₆ + e₇) + μC
      ≤ μN u - h u := by
    intro u
    have h6 := mul_le_mul_of_nonneg_left (hprime u) hA.le
    rw [← key]
    linarith [hsource u, hheight u, hlocal u, hbase u]
  have hmean' : Γ - mainTerm a w lam - (e₂ + e₄ + e₅ + A a * e₆ + e₇) + μC
      ≤ weightedMean d (fun u => μN u - h u) := by
    rw [weightedMean, le_div_iff₀ hD, Finset.mul_sum]
    refine Finset.sum_le_sum (fun u _ => ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hper u) (hd u).le
  linarith [hmean', hmean, hgain]
