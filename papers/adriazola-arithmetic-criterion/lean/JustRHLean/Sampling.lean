import JustRHLean.SamplingIdentity

/-!
# Sparse-sampling estimates for the smoothed prime sum
-/

noncomputable section

namespace JustRH

open Set Real Filter
open ArithmeticFunction hiding log
open Finset BigOperators MeasureTheory intervalIntegral
open scoped Chebyshev Topology

/-- The explicit-formula input needed for sparse sampling at the exponent `Θ`. -/
def SamplingPsiBound (A Θ : ℝ) : Prop :=
  ∀ t : ℝ, 2 ≤ t → |ψ t - t| ≤ A * t ^ Θ * (Real.log (2 * t)) ^ 2

/-- The uniform coefficient in the propagated second term. -/
noncomputable def samplingFactor (A K Θ κ : ℝ) : ℝ :=
  A * K * (2 : ℝ) ^ (-(Θ - 1 - κ))

lemma sampling_integrand_norm_le {A Θ u t y : ℝ}
    (hA : 0 ≤ A) (hΘ : Θ ≤ 1) (hψ : SamplingPsiBound A Θ)
    (hu : 2 ≤ u) (hut : u ≤ t) (hty : t ≤ y) :
    ‖(ψ t - t) / t ^ 2‖ ≤ A * u ^ (Θ - 2) * (Real.log (2 * y)) ^ 2 := by
  have hu0 : 0 < u := by linarith
  have ht2 : 2 ≤ t := hu.trans hut
  have ht0 : 0 < t := by linarith
  have hy0 : 0 < y := ht0.trans_le hty
  have hpow : t ^ (Θ - 2) ≤ u ^ (Θ - 2) :=
    Real.rpow_le_rpow_of_nonpos hu0 hut (by linarith)
  have hlog : (Real.log (2 * t)) ^ 2 ≤ (Real.log (2 * y)) ^ 2 := by
    have h₀ : 0 ≤ Real.log (2 * t) := Real.log_nonneg (by linarith)
    have h₁ : Real.log (2 * t) ≤ Real.log (2 * y) :=
      Real.log_le_log (by positivity) (by gcongr)
    nlinarith [sq_nonneg (Real.log (2 * y) - Real.log (2 * t))]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t ^ 2)]
  calc
    |ψ t - t| / t ^ 2 ≤ (A * t ^ Θ * (Real.log (2 * t)) ^ 2) / t ^ 2 := by
      gcongr
      exact hψ t ht2
    _ = A * t ^ (Θ - 2) * (Real.log (2 * t)) ^ 2 := by
      rw [← Real.rpow_natCast t 2, Real.rpow_sub ht0]
      ring_nf
    _ ≤ A * u ^ (Θ - 2) * (Real.log (2 * y)) ^ 2 := by
      gcongr

lemma sampling_integral_norm_le {A Θ κ K u y : ℝ}
    (hA : 0 ≤ A) (_hK : 0 ≤ K) (hΘ : Θ ≤ 1) (hψ : SamplingPsiBound A Θ)
    (hu : 2 ≤ u) (huy : u ≤ y) (hgap : y - u ≤ K * u ^ (1 - κ)) :
    ‖∫ t in u..y, (ψ t - t) / t ^ 2‖ ≤
      A * K * u ^ (Θ - 1 - κ) * (Real.log (2 * y)) ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hpoint : ∀ t ∈ Set.uIoc u y,
      ‖(ψ t - t) / t ^ 2‖ ≤ A * u ^ (Θ - 2) * (Real.log (2 * y)) ^ 2 := by
    intro t ht
    rw [Set.uIoc_of_le huy] at ht
    exact sampling_integrand_norm_le hA hΘ hψ hu ht.1.le ht.2
  have hmain := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  rw [abs_of_nonneg (sub_nonneg.mpr huy)] at hmain
  calc
    ‖∫ t in u..y, (ψ t - t) / t ^ 2‖ ≤
        (A * u ^ (Θ - 2) * (Real.log (2 * y)) ^ 2) * (y - u) := hmain
    _ ≤ (A * u ^ (Θ - 2) * (Real.log (2 * y)) ^ 2) * (K * u ^ (1 - κ)) := by
      gcongr
    _ = A * K * u ^ (Θ - 1 - κ) * (Real.log (2 * y)) ^ 2 := by
      have hpow : u ^ (Θ - 2) * u ^ (1 - κ) = u ^ (Θ - 1 - κ) := by
        rw [← Real.rpow_add hu0]
        congr 1
        ring
      calc
        (A * u ^ (Θ - 2) * (Real.log (2 * y)) ^ 2) * (K * u ^ (1 - κ)) =
            A * K * (u ^ (Θ - 2) * u ^ (1 - κ)) * (Real.log (2 * y)) ^ 2 := by ring
        _ = A * K * u ^ (Θ - 1 - κ) * (Real.log (2 * y)) ^ 2 := by rw [hpow]

lemma sampling_scaled_integral_le {A Θ κ K u y : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hΘ : Θ ≤ 1) (hκ : 0 < κ) (hψ : SamplingPsiBound A Θ)
    (hu : 2 ≤ u) (huy : u ≤ y) (hgap : y - u ≤ K * u ^ (1 - κ))
    (hratio : y / u ≤ 2) :
    y * ‖∫ t in u..y, (ψ t - t) / t ^ 2‖ ≤
      samplingFactor A K Θ κ * y ^ (Θ - κ) * (Real.log (2 * y)) ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hy0 : 0 < y := hu0.trans_le huy
  let β : ℝ := Θ - 1 - κ
  let B : ℝ := (2 : ℝ) ^ (-β)
  have hβ : β ≤ 0 := by dsimp [β]; linarith
  have hyu : y / 2 ≤ u := by
    have hy_le : y ≤ 2 * u := (div_le_iff₀ hu0).mp hratio
    linarith
  have hhalf : (y / 2) ^ β = B * y ^ β := by
    dsimp [B]
    rw [Real.div_rpow hy0.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hpow : u ^ β ≤ B * y ^ β := by
    rw [← hhalf]
    exact Real.rpow_le_rpow_of_nonpos (half_pos hy0) hyu hβ
  have hInt := sampling_integral_norm_le hA hK hΘ hψ hu huy hgap
  change u ^ (Θ - 1 - κ) ≤ B * y ^ (Θ - 1 - κ) at hpow
  have hyy : y * y ^ (Θ - 1 - κ) = y ^ (Θ - κ) := by
    calc
      y * y ^ (Θ - 1 - κ) = y ^ (1 : ℝ) * y ^ (Θ - 1 - κ) := by rw [Real.rpow_one]
      _ = y ^ ((1 : ℝ) + (Θ - 1 - κ)) := (Real.rpow_add hy0 _ _).symm
      _ = y ^ (Θ - κ) := by congr 1; ring
  calc
    y * ‖∫ t in u..y, (ψ t - t) / t ^ 2‖ ≤
        y * (A * K * u ^ (Θ - 1 - κ) * (Real.log (2 * y)) ^ 2) := by gcongr
    _ ≤ y * (A * K * (B * y ^ (Θ - 1 - κ)) * (Real.log (2 * y)) ^ 2) := by gcongr
    _ = samplingFactor A K Θ κ * y ^ (Θ - κ) * (Real.log (2 * y)) ^ 2 := by
      dsimp [samplingFactor]
      change y * (A * K * (B * y ^ (Θ - 1 - κ)) * (Real.log (2 * y)) ^ 2) =
        A * K * B * y ^ (Θ - κ) * (Real.log (2 * y)) ^ 2
      rw [← hyy]
      ring

lemma sampling_node_bound {theta Θ κ C K A u y : ℝ}
    (htheta0 : 0 ≤ theta) (hΘ : Θ ≤ 1) (hκ : 0 < κ)
    (hC : 0 < C) (hK : 0 < K) (hA : 0 < A) (hψ : SamplingPsiBound A Θ)
    (hu : 2 ≤ u) (huy : u ≤ y) (hgap : y - u ≤ K * u ^ (1 - κ))
    (hratio : y / u ≤ 2) (hnode : G u ≤ C * u ^ theta) :
    G y ≤ 2 * C * y ^ theta + samplingFactor A K Θ κ * y ^ (Θ - κ) *
      (Real.log (2 * y)) ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hy0 : 0 < y := hu0.trans_le huy
  have hfirst : (y / u) * G u ≤ 2 * C * y ^ theta := by
    calc
      (y / u) * G u ≤ (y / u) * (C * u ^ theta) := by gcongr
      _ ≤ (y / u) * (C * y ^ theta) := by gcongr
      _ ≤ 2 * (C * y ^ theta) := by gcongr
      _ = 2 * C * y ^ theta := by ring
  have hInt : y * (∫ t in u..y, (ψ t - t) / t ^ 2) ≤
      samplingFactor A K Θ κ * y ^ (Θ - κ) * (Real.log (2 * y)) ^ 2 := by
    have hnorm := sampling_scaled_integral_le hA.le hK.le hΘ hκ hψ hu huy hgap hratio
    exact (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hy0.le).trans hnorm
  rw [sampling_identity hu huy]
  exact add_le_add hfirst hInt


lemma sampling_ratio_le_two {κ K Y u y : ℝ}
    (hY : 0 < Y) (_hK : 0 < K) (hκ : 0 < κ) (hKY : K ≤ Y ^ κ)
    (huY : Y ≤ u) (hgap : y - u ≤ K * u ^ (1 - κ)) : y / u ≤ 2 := by
  have hu0 : 0 < u := hY.trans_le huY
  have hbig : K * u ^ (1 - κ) ≤ u := by
    calc
      K * u ^ (1 - κ) ≤ Y ^ κ * u ^ (1 - κ) := by gcongr
      _ ≤ u ^ κ * u ^ (1 - κ) := by gcongr
      _ = u := by
        rw [← Real.rpow_add hu0]
        convert Real.rpow_one u using 2
        ring
  apply (div_le_iff₀ hu0).mpr
  linarith

lemma mesh_start_le {ν : ℕ} {x : ℕ → ℝ}
    (hmono : ∀ i < ν, x i < x (i + 1)) : ∀ i ≤ ν, x 0 ≤ x i := by
  intro i
  induction i with
  | zero => intro _; exact le_rfl
  | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (hmono k (by omega)).le

lemma exists_mesh_preceding {y : ℝ} (ν : ℕ) (x : ℕ → ℝ) :
    x 0 ≤ y → y ≤ x ν →
      y = x 0 ∨ ∃ i < ν, x i ≤ y ∧ y ≤ x (i + 1) := by
  induction ν generalizing x with
  | zero =>
      intro h₀ h₁
      left
      exact le_antisymm h₁ h₀
  | succ n ih =>
      intro h₀ h₁
      by_cases hyn : y ≤ x n
      · rcases ih x h₀ hyn with heq | ⟨i, hi, hlo, hhi⟩
        · exact Or.inl heq
        · exact Or.inr ⟨i, by omega, hlo, hhi⟩
      · exact Or.inr ⟨n, Nat.lt_succ_self n, le_of_not_ge hyn, h₁⟩

lemma sampling_mesh_bound {theta Θ κ C K A lam Y : ℝ} {ν : ℕ} {x : ℕ → ℝ}
    (htheta0 : 0 ≤ theta) (hΘ : Θ ≤ 1) (hκ : 0 < κ)
    (hC : 0 < C) (hK : 0 < K) (hA : 0 < A) (hψ : SamplingPsiBound A Θ)
    (hY : 2 ≤ Y) (hKY : K ≤ Y ^ κ)
    (hx0 : x 0 = Y) (hxν : x ν = Y ^ lam)
    (hx : ∀ i < ν, x i < x (i + 1) ∧ x (i + 1) - x i ≤ K * x i ^ (1 - κ))
    (hnode : ∀ i ≤ ν, G (x i) ≤ C * x i ^ theta) :
    ∀ y ∈ Set.Icc Y (Y ^ lam),
      G y ≤ 2 * C * y ^ theta + samplingFactor A K Θ κ * y ^ (Θ - κ) *
        (Real.log (2 * y)) ^ 2 := by
  intro y hy
  have hstart : x 0 ≤ y := by rw [hx0]; exact hy.1
  have hend : y ≤ x ν := by rw [hxν]; exact hy.2
  rcases exists_mesh_preceding (y := y) ν x hstart hend with heq | ⟨i, hi, hlo, hhi⟩
  · subst y
    have hx0pos : 0 < x 0 := by rw [hx0]; linarith
    have hu : 2 ≤ x 0 := by rw [hx0]; exact hY
    apply sampling_node_bound htheta0 hΘ hκ hC hK hA hψ hu le_rfl
    · simp only [sub_self]
      positivity
    · rw [div_self hx0pos.ne']
      norm_num
    · exact hnode 0 (Nat.zero_le ν)
  · have hxi0 : x 0 ≤ x i := mesh_start_le (fun j hj => (hx j hj).1) i hi.le
    have hu : 2 ≤ x i := by
      have hYxi : Y ≤ x i := by rw [← hx0]; exact hxi0
      exact hY.trans hYxi
    have hgap : y - x i ≤ K * x i ^ (1 - κ) := by
      have h₁ : y - x i ≤ x (i + 1) - x i := by linarith
      exact h₁.trans (hx i hi).2
    have hratio : y / x i ≤ 2 := by
      have hYxi : Y ≤ x i := by rw [← hx0]; exact hxi0
      exact sampling_ratio_le_two (by linarith) hK hκ hKY hYxi hgap
    exact sampling_node_bound htheta0 hΘ hκ hC hK hA hψ hu hlo hgap hratio
      (hnode i hi.le)


lemma exists_rpow_log_sq_le {α β : ℝ} (hαβ : α < β) :
    ∃ Y₀ > 1, ∀ y ≥ Y₀, y ^ α * (Real.log (2 * y)) ^ 2 ≤ y ^ β := by
  let δ : ℝ := (β - α) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hcomp := (isLittleO_log_rpow_atTop hδ).comp_tendsto
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hcomp' : (fun y : ℝ => Real.log (2 * y)) =o[atTop] (fun y => (2 * y) ^ δ) := by
    simpa only [Function.comp_def, id_eq] using hcomp
  have hnormalized : (fun y : ℝ => Real.log (2 * y)) =o[atTop]
      (fun y => (2 : ℝ) ^ δ * y ^ δ) := by
    apply hcomp'.congr' (Filter.EventuallyEq.rfl)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    exact Real.mul_rpow (by positivity) hy
  have hlog : (fun y : ℝ => Real.log (2 * y)) =o[atTop] (fun y => y ^ δ) :=
    hnormalized.of_const_mul_right
  have hsq₀ := hlog.pow (by norm_num : 0 < 2)
  have hsq : (fun y : ℝ => (Real.log (2 * y)) ^ 2) =o[atTop]
      (fun y => y ^ (β - α)) := by
    apply hsq₀.congr' (Filter.EventuallyEq.rfl)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    congr 1
    dsimp [δ]
    ring
  have hprod := (Asymptotics.isBigO_refl (fun y : ℝ => y ^ α) atTop).mul_isLittleO hsq
  have hfinal : (fun y : ℝ => y ^ α * (Real.log (2 * y)) ^ 2) =o[atTop]
      (fun y => y ^ β) := by
    apply hprod.congr' (Filter.EventuallyEq.rfl)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [← Real.rpow_add hy]
    congr 1
    ring
  have hev : ∀ᶠ y in atTop, y ^ α * (Real.log (2 * y)) ^ 2 ≤ y ^ β := by
    filter_upwards [hfinal.bound (by norm_num : (0 : ℝ) < 1),
      eventually_gt_atTop (1 : ℝ)] with y hy hy1
    have hy0 : 0 < y := one_pos.trans hy1
    have hlog0 : 0 ≤ Real.log (2 * y) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hy
    simpa using hy
  rcases eventually_atTop.1 hev with ⟨Y₀, hY₀⟩
  refine ⟨max Y₀ 2, lt_max_of_lt_right one_lt_two, fun y hy =>
    hY₀ y (le_trans (le_max_left _ _) hy)⟩


lemma sampling_mesh_bound_pow {theta theta' Θ κ C K A lam : ℝ}
    (htheta0 : 0 ≤ theta) (hthetatheta' : theta ≤ theta') (hΘ : Θ ≤ 1)
    (hΘκ : Θ - κ < theta') (hκ : 0 < κ)
    (hC : 0 < C) (hK : 0 < K) (hA : 0 < A) (hψ : SamplingPsiBound A Θ) :
    ∃ C' > 0, ∃ Y₀ > 1, ∀ Y ≥ Y₀, ∀ (ν : ℕ) (x : ℕ → ℝ),
      x 0 = Y → x ν = Y ^ lam → K ≤ Y ^ κ →
      (∀ i < ν, x i < x (i + 1) ∧ x (i + 1) - x i ≤ K * x i ^ (1 - κ)) →
      (∀ i ≤ ν, G (x i) ≤ C * x i ^ theta) →
      ∀ y ∈ Set.Icc Y (Y ^ lam), G y ≤ C' * y ^ theta' := by
  obtain ⟨Ylog, hYlog, hlog⟩ := exists_rpow_log_sq_le hΘκ
  have hevK : ∀ᶠ Y : ℝ in atTop, K ≤ Y ^ κ :=
    (tendsto_rpow_atTop hκ).eventually (eventually_ge_atTop K)
  rcases eventually_atTop.1 hevK with ⟨YK, hYK⟩
  have hfacpos : 0 < samplingFactor A K Θ κ := by
    unfold samplingFactor
    positivity
  let Y₀ : ℝ := max 2 (max Ylog YK)
  have hY₀ : 1 < Y₀ := by
    dsimp [Y₀]
    exact one_lt_two.trans_le (le_max_left _ _)
  refine ⟨2 * C + samplingFactor A K Θ κ, by positivity, Y₀, hY₀, ?_⟩
  intro Y hY ν x hx0 hxν hKY hx hnode y hy
  have hY₂ : 2 ≤ Y := le_trans (le_max_left _ _) hY
  have hYlogY : Ylog ≤ Y :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY
  have hlogY : ∀ z ≥ Y, z ^ (Θ - κ) * (Real.log (2 * z)) ^ 2 ≤ z ^ theta' := by
    intro z hz
    exact hlog z (hYlogY.trans hz)
  have hmain := sampling_mesh_bound htheta0 hΘ hκ hC hK hA hψ hY₂ hKY hx0 hxν hx hnode y hy
  have hθpow : y ^ theta ≤ y ^ theta' := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [hy.1]) hthetatheta'
  have hlogy : y ^ (Θ - κ) * (Real.log (2 * y)) ^ 2 ≤ y ^ theta' :=
    hlogY y hy.1
  have hfac : 0 ≤ samplingFactor A K Θ κ := hfacpos.le
  calc
    G y ≤ 2 * C * y ^ theta + samplingFactor A K Θ κ * y ^ (Θ - κ) *
        (Real.log (2 * y)) ^ 2 := hmain
    _ ≤ 2 * C * y ^ theta' + samplingFactor A K Θ κ * y ^ theta' := by
      have h₁ : 2 * C * y ^ theta ≤ 2 * C * y ^ theta' := by gcongr
      have h₂ : samplingFactor A K Θ κ * y ^ (Θ - κ) * (Real.log (2 * y)) ^ 2 ≤
          samplingFactor A K Θ κ * y ^ theta' := by
        calc
          samplingFactor A K Θ κ * y ^ (Θ - κ) * (Real.log (2 * y)) ^ 2 =
              samplingFactor A K Θ κ *
                (y ^ (Θ - κ) * (Real.log (2 * y)) ^ 2) := by ring
          _ ≤ samplingFactor A K Θ κ * y ^ theta' :=
            mul_le_mul_of_nonneg_left hlogy hfac
      exact add_le_add h₁ h₂
    _ = (2 * C + samplingFactor A K Θ κ) * y ^ theta' := by ring


/-- Sparse sampling from the three remaining analytic interfaces. -/
theorem sparse_sampling_of_analytic_inputs
    (theta lam κ C K A Θ : ℝ)
    (htheta0 : 0 ≤ theta) (_htheta1 : theta < 1)
    (hlam : 1 < lam) (hκ0 : 0 < κ) (_hκ1 : κ < 1)
    (hC : 0 < C) (hK : 0 < K) (hA : 0 < A) (hΘ1 : Θ ≤ 1)
    (hψ : SamplingPsiBound A Θ)
    (hΘmem : ∀ s : ℂ, riemannZeta s = 0 →
      (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re ≤ Θ)
    (hΘsup : ∀ tau : ℝ, (∀ s : ℂ, riemannZeta s = 0 →
      (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re ≤ tau) → Θ ≤ tau)
    (hwindow : ∀ (a b c : ℝ), 0 ≤ a → a < 1 → 1 < b → 0 < c →
      (∀ R : ℝ, ∃ Y ≥ R, ∀ z ∈ Set.Icc Y (Y ^ b), G z ≤ c * z ^ a) →
      ∀ s : ℂ, a < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (h : ∀ Y₀ : ℝ, ∃ Y ≥ Y₀, ∃ (ν : ℕ) (x : ℕ → ℝ),
      x 0 = Y ∧ x ν = Y ^ lam ∧
      (∀ i < ν, x i < x (i + 1) ∧ x (i + 1) - x i ≤ K * x i ^ (1 - κ)) ∧
      (∀ i ≤ ν, G (x i) ≤ C * x i ^ theta)) :
    ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      s.re ≤ theta := by
  have hevK : ∀ᶠ Y : ℝ in atTop, K ≤ Y ^ κ :=
    (tendsto_rpow_atTop hκ0).eventually (eventually_ge_atTop K)
  rcases eventually_atTop.1 hevK with ⟨YK, hYK⟩
  intro s hs hsneg hs1
  by_cases hΘtheta : Θ ≤ theta
  · exact (hΘmem s hs hsneg hs1).trans hΘtheta
  · have hθΘ : theta < Θ := lt_of_not_ge hΘtheta
    let M : ℝ := max theta (Θ - κ)
    let theta' : ℝ := (M + Θ) / 2
    have hMΘ : M < Θ := by dsimp [M]; exact max_lt hθΘ (by linarith)
    have hMθ' : M < theta' := by dsimp [theta']; linarith
    have hθ'Θ : theta' < Θ := by dsimp [theta']; linarith
    have hθθ' : theta ≤ theta' := (le_max_left _ _).trans hMθ'.le
    have hΘκθ' : Θ - κ < theta' := (le_max_right _ _).trans_lt hMθ'
    have hθ'0 : 0 ≤ theta' := htheta0.trans hθθ'
    have hθ'1 : theta' < 1 := hθ'Θ.trans_le hΘ1
    obtain ⟨C', hC', Y₀, hY₀, hprop⟩ := sampling_mesh_bound_pow
      htheta0 hθθ' hΘ1 hΘκθ' hκ0 hC hK hA hψ (lam := lam)
    have hfull : ∀ R : ℝ, ∃ Y ≥ R, ∀ z ∈ Set.Icc Y (Y ^ lam),
        G z ≤ C' * z ^ theta' := by
      intro R
      obtain ⟨Y, hYR, ν, x, hx0, hxν, hx, hn⟩ := h (max (max R Y₀) YK)
      have hY₀Y : Y₀ ≤ Y :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hYR
      have hRY : R ≤ Y :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hYR
      have hKY : K ≤ Y ^ κ := hYK Y (le_trans (le_max_right _ _) hYR)
      exact ⟨Y, hRY, fun z hz => hprop Y hY₀Y ν x hx0 hxν hKY hx hn z hz⟩
    have hno : ∀ s : ℂ, riemannZeta s = 0 →
        (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re ≤ theta' := by
      intro z hz hzneg hz1
      by_contra hgt
      have hθ'z : theta' < z.re := lt_of_not_ge hgt
      exact hwindow theta' lam C' hθ'0 hθ'1 hlam hC' hfull z hθ'z hz1 hz
    have hcontra := hΘsup theta' hno
    linarith

end JustRH
