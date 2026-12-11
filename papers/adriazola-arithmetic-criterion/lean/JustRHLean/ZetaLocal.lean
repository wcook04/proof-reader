import Mathlib

/-!
# JustRH, Section 2: the local structure of the Mellin transform

`zetaPhi s = -ζ'(s)/ζ(s) · 1/(s(s-1)) - 1/(s-1)² + (1+γ)/(s-1)` is the right side of
`eq:mellin-transform`.

* `analyticAt_zetaPhi`: it is analytic away from `0`, `1` and the zeros of `ζ`.
* `zetaPhi_at_one`: the two correction terms cancel the principal part at `s = 1`.
* `zetaPhi_principal`: at a point `p ≠ 0, 1` it has at most a simple pole, with residue
  `-m/(p(p-1))`, where `m` is the order of vanishing of `ζ` at `p` (`eq:pole-residue`).
-/

noncomputable section

namespace JustRH

open Set Filter Topology

/-- The right side of `eq:mellin-transform`. -/
def zetaPhi (s : ℂ) : ℂ :=
  -deriv riemannZeta s / riemannZeta s / (s * (s - 1)) - 1 / (s - 1) ^ 2 +
    (1 + (Real.eulerMascheroniConstant : ℂ)) / (s - 1)

lemma analyticAt_zetaPhi {p : ℂ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hζ : riemannZeta p ≠ 0) :
    AnalyticAt ℂ zetaPhi p := by
  have hz : AnalyticAt ℂ riemannZeta p := analyticOn_riemannZeta p hp1
  have h1 : AnalyticAt ℂ (fun s : ℂ => s - 1) p := analyticAt_id.sub analyticAt_const
  have hne : p - 1 ≠ 0 := sub_ne_zero.2 hp1
  have hd : AnalyticAt ℂ (fun s : ℂ => -deriv riemannZeta s) p := hz.deriv.neg
  exact (((hd.div hz hζ).div (analyticAt_id.mul h1) (mul_ne_zero hp0 hne)).sub
    (analyticAt_const.div (h1.pow 2) (pow_ne_zero 2 hne))).add (analyticAt_const.div h1 hne)

/-- The cancellation at `s = 1`. -/
lemma zetaPhi_at_one :
    ∃ e : ℂ → ℂ, AnalyticAt ℂ e 1 ∧ ∀ᶠ s in 𝓝[≠] (1 : ℂ), zetaPhi s = e s := by
  have hg : AnalyticAt ℂ riemannZeta₁ 1 := differentiable_riemannZeta₁.analyticAt 1
  set h : ℂ → ℂ := fun s => (1 + (Real.eulerMascheroniConstant : ℂ)) * s - 1 -
    deriv riemannZeta₁ s / riemannZeta₁ s with hh_def
  have hh : AnalyticAt ℂ h 1 :=
    ((analyticAt_const.mul analyticAt_id).sub analyticAt_const).sub
      (hg.deriv.div hg (by simp))
  have hh1 : h 1 = 0 := by simp [hh_def]
  have hds : AnalyticAt ℂ (dslope h 1) 1 := by
    obtain ⟨P, hP⟩ := hh
    exact ⟨_, hP.dslope_fslope⟩
  refine ⟨fun s => dslope h 1 s / s, hds.div analyticAt_id one_ne_zero, ?_⟩
  have e1 : ∀ᶠ s in 𝓝 (1 : ℂ), riemannZeta₁ s ≠ 0 := riemannZeta₁_ne_zero_of_near_one
  have e2 : ∀ᶠ s in 𝓝 (1 : ℂ), s ≠ 0 := continuousAt_id.eventually_ne one_ne_zero
  rw [eventually_nhdsWithin_iff]
  filter_upwards [e1, e2] with s h1 h2 hs
  have hs' : s ≠ 1 := hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs'
  simp only [zetaPhi]
  rw [dslope_of_ne _ hs', slope_def_field, hh1, sub_zero, hh_def,
    riemannZeta_eq_inv_sub_mul hs', deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs']
  field_simp
  ring

/-- The principal part at a point `p ≠ 0, 1`. -/
lemma zetaPhi_principal {p : ℂ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    ∃ (m : ℕ) (e : ℂ → ℂ), AnalyticAt ℂ e p ∧ (riemannZeta p = 0 → 1 ≤ m) ∧
      ∀ᶠ s in 𝓝[≠] p, zetaPhi s = (-(m : ℂ) / (p * (p - 1))) / (s - p) + e s := by
  have hz : AnalyticAt ℂ riemannZeta p := analyticOn_riemannZeta p hp1
  have hnz : ¬∀ᶠ z in 𝓝 p, riemannZeta z = 0 := by
    intro h
    have h2 := analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected hp1 h
    exact riemannZeta_ne_zero_of_one_le_re (s := 2) (by simp)
      (h2 (by simp : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ)))
  obtain ⟨n, ζ₁, hζ₁, hζ₁p, heq⟩ := hz.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hnz
  have hp1' : p - 1 ≠ 0 := sub_ne_zero.2 hp1
  have hsub : AnalyticAt ℂ (fun s : ℂ => s - 1) p := analyticAt_id.sub analyticAt_const
  have hden : AnalyticAt ℂ (fun s : ℂ => s * (s - 1)) p := analyticAt_id.mul hsub
  refine ⟨n, fun s => -(deriv ζ₁ s / ζ₁ s) / (s * (s - 1)) +
      (n : ℂ) * (s + p - 1) / (s * (s - 1) * (p * (p - 1))) - 1 / (s - 1) ^ 2 +
      (1 + (Real.eulerMascheroniConstant : ℂ)) / (s - 1), ?_, ?_, ?_⟩
  · have hD : AnalyticAt ℂ (fun s : ℂ => -(deriv ζ₁ s / ζ₁ s)) p := (hζ₁.deriv.div hζ₁ hζ₁p).neg
    have hlin : AnalyticAt ℂ (fun s : ℂ => (n : ℂ) * (s + p - 1)) p :=
      analyticAt_const.mul ((analyticAt_id.add analyticAt_const).sub analyticAt_const)
    exact (((hD.div hden (mul_ne_zero hp0 hp1')).add
      (hlin.div (hden.mul analyticAt_const)
        (mul_ne_zero (mul_ne_zero hp0 hp1') (mul_ne_zero hp0 hp1')))).sub
      (analyticAt_const.div (hsub.pow 2) (pow_ne_zero 2 hp1'))).add
      (analyticAt_const.div hsub hp1')
  · intro h0
    by_contra hn
    have hn0 : n = 0 := by omega
    have := heq.self_of_nhds
    rw [hn0, h0] at this
    simp at this
    exact hζ₁p this.symm
  · have e1 : ∀ᶠ s in 𝓝 p, ∀ᶠ y in 𝓝 s, riemannZeta y = (y - p) ^ n • ζ₁ y := heq.eventually_nhds
    have e2 : ∀ᶠ s in 𝓝 p, AnalyticAt ℂ ζ₁ s := hζ₁.eventually_analyticAt
    have e3 : ∀ᶠ s in 𝓝 p, ζ₁ s ≠ 0 := hζ₁.continuousAt.eventually_ne hζ₁p
    have e4 : ∀ᶠ s in 𝓝 p, s ≠ 0 := continuousAt_id.eventually_ne hp0
    have e5 : ∀ᶠ s in 𝓝 p, s ≠ 1 := continuousAt_id.eventually_ne hp1
    rw [eventually_nhdsWithin_iff]
    filter_upwards [e1, e2, e3, e4, e5] with s h1 h2 h3 h4 h5 hsp
    have hsp' : s - p ≠ 0 := sub_ne_zero.2 hsp
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h5
    have hval : riemannZeta s = (s - p) ^ n * ζ₁ s := by simpa using h1.self_of_nhds
    have hder : deriv riemannZeta s =
        n * (s - p) ^ (n - 1) * ζ₁ s + (s - p) ^ n * deriv ζ₁ s := by
      have ha0 := ((hasDerivAt_id s).sub_const p).pow n
      have ha : HasDerivAt (fun y : ℂ => (y - p) ^ n) (n * (s - p) ^ (n - 1)) s := by
        have e : (fun y : ℂ => (y - p) ^ n) = (fun x : ℂ => x - p) ^ n := rfl
        rw [e]; simpa using ha0
      have hd := ha.mul h2.differentiableAt.hasDerivAt
      have h6 : deriv riemannZeta s = deriv (fun y : ℂ => (y - p) ^ n * ζ₁ y) s :=
        Filter.EventuallyEq.deriv_eq (show riemannZeta =ᶠ[𝓝 s] fun y : ℂ => (y - p) ^ n * ζ₁ y
          from h1.mono fun y hy => by simpa using hy)
      rw [h6]
      exact hd.deriv
    have hpow : (n : ℂ) * (s - p) ^ (n - 1) * (s - p) = n * (s - p) ^ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [mul_assoc, pow_sub_one_mul hn.ne']
    have hpn : (s - p) ^ n ≠ 0 := pow_ne_zero _ hsp'
    have hlog : deriv riemannZeta s / riemannZeta s = n / (s - p) + deriv ζ₁ s / ζ₁ s := by
      rw [hder, hval]
      field_simp
      linear_combination (ζ₁ s) * hpow
    simp only [zetaPhi]
    rw [neg_div, hlog]
    field_simp
    ring

end JustRH
