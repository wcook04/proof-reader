import JustRHLean.PrimeSum

/-!
# The sampling integral identity
-/


noncomputable section

namespace JustRH

open Set Real
open ArithmeticFunction hiding log
open Finset BigOperators MeasureTheory intervalIntegral
open scoped Chebyshev Topology

/-- JustRH Section 2, `eq:sampling-identity`. -/
theorem sampling_identity {u y : ℝ} (hu : 2 ≤ u) (huy : u ≤ y) :
    G y = (y / u) * G u + y * (∫ t in u..y, (ψ t - t) / t ^ 2) := by
  have hu0 : 0 < u := by linarith
  have hy0 : 0 < y := hu0.trans_le huy
  have hf_diff : ∀ t ∈ Set.Icc u y, DifferentiableAt ℝ (fun x : ℝ => x⁻¹) t := by
    intro t ht
    exact differentiableAt_inv (hu0.trans_le ht.1).ne'
  have hf_int : IntegrableOn (deriv fun x : ℝ => x⁻¹) (Set.Icc u y) := by
    rw [deriv_inv']
    apply ContinuousOn.integrableOn_Icc
    exact ((continuousOn_id.pow 2).inv₀ (fun (x : ℝ) (hx : x ∈ Set.Icc u y) =>
      pow_ne_zero 2 (hu0.trans_le hx.1).ne')).neg
  have habel := sum_mul_eq_sub_sub_integral_mul
    (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ))
    (f := fun x : ℝ => x⁻¹) hu0.le huy hf_diff hf_int
  rw [← intervalIntegral.integral_of_le huy] at habel
  have habel' :
      (∑ k ∈ Ioc ⌊u⌋₊ ⌊y⌋₊, (k : ℝ)⁻¹ * ArithmeticFunction.vonMangoldt k) =
        y⁻¹ * ψ y - u⁻¹ * ψ u + ∫ t in u..y, (t ^ 2)⁻¹ * ψ t := by
    simpa only [← Chebyshev.psi_eq_sum_Icc, deriv_inv', neg_mul,
      intervalIntegral.integral_neg, sub_neg_eq_add] using habel
  have hψset : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹ * ψ t) (Set.Icc u y) := by
    simpa [Chebyshev.psi_eq_sum_Icc, deriv_inv'] using
      (integrableOn_mul_sum_Icc (m := 0)
        (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ)) hu0.le hf_int).neg
  have hψint : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹ * ψ t) volume u y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huy).mpr hψset
  have hinvint : IntervalIntegrable (fun t : ℝ => t⁻¹) volume u y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huy).mpr
      ((continuousOn_id.inv₀ (fun (x : ℝ) (hx : x ∈ Set.Icc u y) =>
        (hu0.trans_le hx.1).ne')).integrableOn_Icc)
  have hInt : (∫ t in u..y, (ψ t - t) / t ^ 2) =
      (∫ t in u..y, (t ^ 2)⁻¹ * ψ t) - Real.log (y / u) := by
    have hpoint : Set.EqOn (fun t : ℝ => (ψ t - t) / t ^ 2)
        (fun t : ℝ => (t ^ 2)⁻¹ * ψ t - t⁻¹) (Set.uIcc u y) := by
      intro t ht
      rw [Set.uIcc_of_le huy] at ht
      have ht0 : t ≠ 0 := (hu0.trans_le ht.1).ne'
      field_simp [ht0]
    rw [intervalIntegral.integral_congr hpoint,
      intervalIntegral.integral_sub hψint hinvint,
      integral_inv (notMem_uIcc_of_lt hu0 hy0)]
  have hIcc (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  let q : ℝ → ℝ := fun x =>
    ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (k : ℝ)⁻¹ * ArithmeticFunction.vonMangoldt k
  have hqdiff :
      q y - q u = ∑ k ∈ Ioc ⌊u⌋₊ ⌊y⌋₊,
        (k : ℝ)⁻¹ * ArithmeticFunction.vonMangoldt k := by
    dsimp [q]
    simp_rw [hIcc]
    have hs := Finset.sum_Ioc_consecutive
      (fun k : ℕ => (k : ℝ)⁻¹ * ArithmeticFunction.vonMangoldt k)
      (Nat.zero_le ⌊u⌋₊) (Nat.floor_le_floor huy)
    rw [← hs]
    ring
  have hG (x : ℝ) :
      G x = x * q x - ψ x - x * Real.log x +
        (1 + Real.eulerMascheroniConstant) * x := by
    have hpsi : ψ x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt k : ℝ) := by
      rw [Chebyshev.psi, ← hIcc]
    have hterm (k : ℕ) :
        (ArithmeticFunction.vonMangoldt k : ℝ) * (x / (k : ℝ) - 1) =
          x * ((k : ℝ)⁻¹ * ArithmeticFunction.vonMangoldt k) -
            ArithmeticFunction.vonMangoldt k := by
      by_cases hk : k = 0
      · subst k; simp
      · field_simp [Nat.cast_ne_zero.mpr hk]
    rw [JustRH.G, hpsi]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hscaled : G y / y - G u / u =
      q y - q u - (y⁻¹ * ψ y - u⁻¹ * ψ u) - (Real.log y - Real.log u) := by
    rw [hG y, hG u]
    field_simp [hy0.ne', hu0.ne']
    ring
  have hmain : G y / y - G u / u =
      (∫ t in u..y, (t ^ 2)⁻¹ * ψ t) - (Real.log y - Real.log u) := by
    rw [hscaled]
    rw [← hqdiff] at habel'
    linarith
  have htotal : G y / y - G u / u = ∫ t in u..y, (ψ t - t) / t ^ 2 := by
    rw [hInt, Real.log_div hy0.ne' hu0.ne']
    exact hmain
  calc
    G y = y * (G y / y) := by field_simp [hy0.ne']
    _ = y * (G u / u + (G y / y - G u / u)) := by ring
    _ = y * (G u / u + (∫ t in u..y, (ψ t - t) / t ^ 2)) := by rw [htotal]
    _ = (y / u) * G u + y * (∫ t in u..y, (ψ t - t) / t ^ 2) := by ring

end JustRH


#print axioms JustRH.sampling_identity
