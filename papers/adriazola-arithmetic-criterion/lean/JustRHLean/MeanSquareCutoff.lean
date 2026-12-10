import Mathlib
import JustRHLean.Upstream.Formalism.GL3MeanSquares.GenusMeanAsymptotics.JacobiCharacterSums.MSqMain

/-!
# Mean squares of sharp-cutoff sums over a family of prime moduli

Long manuscript, Proposition 5.4 (`meansq`), in the form the window step needs.

`meansq_abstract` is the deterministic core of the upstream theorem `meanSquareHypW_of_pnt`
(`leanprover-community/riemann-hypothesis`, revision `40e56bab`): for nonnegative coefficients `c`
supported on prime powers `n ≤ N`, and a family `PP` of primes `q ≡ a₀ (mod m₀)` with `q > N²` whose
Jacobi sums `∑_{q ∈ PP} (q/s)` are at most `η |PP|` for every admissible `s ≤ N²` apart from one
value `nstar`, the mean square of `∑_{n ≤ N} c(n) κ(n) (n/q)` over `PP` is bounded by the diagonal
quantities `sP`, `RR` of the upstream development.

`theta_meansq` specializes to `c = Λ` with the cutoff `N = u`. The diagonal quantities are bounded
by the upstream estimates for the smoothed weight `cN u`, which agrees with `Λ` on `n ≤ u`.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

noncomputable section

namespace JustRH

open Finset Classical
open Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds
open Formalism.HermitianLattices.ZeroFreeRegionGL2
open ArithmeticFunction (vonMangoldt)

/-- The deterministic mean-square inequality. -/
theorem meansq_abstract (PP : Finset ℕ) (m₀ a₀ N : ℕ) (h8 : 8 ∣ m₀) (hcop : a₀.Coprime m₀)
    (c : ℕ → ℝ) (hc0 : ∀ n, 0 ≤ c n) (hcpp : ∀ n, c n ≠ 0 → IsPrimePow n)
    (κ : ℕ → ℂ) (hκ : ∀ n, ‖κ n‖ ≤ 1)
    (hbig : ∀ q ∈ PP, q.Prime ∧ q % m₀ = a₀ % m₀ ∧ N * N < q)
    (η : ℝ) (hη : 0 ≤ η) (nstar : ℕ) (hns1 : 1 < nstar)
    (hns : ∀ s : ℕ, 1 < s → Odd s → Squarefree s → s.Coprime m₀ → s ≤ N ^ 2 → s ≠ nstar →
      |∑ q ∈ PP, (jacobiSym (q : ℤ) s : ℝ)| ≤ η * (PP.card : ℝ))
    (B : ℝ) (hB : ∀ p, sP c N p ≤ B) :
    (∑ q ∈ PP, ‖∑ n ∈ Icc 1 N, ((c n : ℝ) : ℂ) * κ n * ((jacobiSym (n : ℤ) q : ℤ) : ℂ)‖ ^ 2) ≤
      ((∑ p ∈ (Icc 1 N).filter Nat.Prime, sP c N p ^ 2) + RR c m₀ N ^ 2
        + (2 * B ^ 2 + 2 * B * RR c m₀ N) + η * (∑ n ∈ Icc 1 N, c n) ^ 2) * (PP.card : ℝ) := by
  have hPc : (0 : ℝ) ≤ (PP.card : ℝ) := Nat.cast_nonneg _
  have hbig' : ∀ n ∈ Icc 1 N, ∀ n' ∈ Icc 1 N, ∀ q ∈ PP,
      q.Prime ∧ q % m₀ = a₀ % m₀ ∧ n * n' < q := by
    intro n hn n' hn' q hq
    obtain ⟨h1, h2, h3⟩ := hbig q hq
    exact ⟨h1, h2, lt_of_le_of_lt (Nat.mul_le_mul (Finset.mem_Icc.mp hn).2 (Finset.mem_Icc.mp hn').2) h3⟩
  have step1 := meansq_expand PP (Icc 1 N) c hc0 κ hκ (fun n q => jacobiSym (n : ℤ) q)
  have step2 := meansq_split (Icc 1 N) c hc0 (fun n n' => soutPart m₀ (n * n'))
    (fun n n' => |∑ q ∈ PP, ((jacobiSym (n : ℤ) q * jacobiSym (n' : ℤ) q : ℤ) : ℝ)|) (PP.card : ℝ)
    η hPc hη nstar
    (by
      intro n hn n' hn'
      change |∑ q ∈ PP, ((jacobiSym (n : ℤ) q * jacobiSym (n' : ℤ) q : ℤ) : ℝ)| ≤ _
      rw [abs_pair_sum_eq PP m₀ a₀ n n' h8 hcop (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn').1
        (hbig' n hn n' hn')]
      exact abs_sum_jacobi_le PP _)
    (by
      intro n hn n' hn' e1 e2
      change |∑ q ∈ PP, ((jacobiSym (n : ℤ) q * jacobiSym (n' : ℤ) q : ℤ) : ℝ)| ≤ _
      have hn1 := (Finset.mem_Icc.mp hn)
      have hn1' := (Finset.mem_Icc.mp hn')
      rw [abs_pair_sum_eq PP m₀ a₀ n n' h8 hcop hn1.1 hn1'.1 (hbig' n hn n' hn')]
      have hpos := soutPart_pos m₀ (n * n')
      refine hns _ (by change soutPart m₀ (n * n') ≠ 1 at e1; omega)
        (soutPart_odd m₀ _ (dvd_trans (by norm_num) h8)) (soutPart_squarefree m₀ _)
        (soutPart_coprime m₀ _) ?_ e2
      refine (soutPart_le m₀ _ (Nat.mul_pos hn1.1 hn1'.1)).trans ?_
      rw [sq]
      exact Nat.mul_le_mul hn1.2 hn1'.2)
  have hp1 := pairs_one c hc0 hcpp m₀ N
  have hpr := pairs_r c hc0 hcpp m₀ N nstar hns1 B hB
  refine step1.trans (step2.trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ hPc
  linarith

/-- The von Mangoldt function as a real sequence. -/
def Lam (n : ℕ) : ℝ := vonMangoldt n

lemma Lam_nonneg (n : ℕ) : 0 ≤ Lam n := ArithmeticFunction.vonMangoldt_nonneg

lemma Lam_primePow (n : ℕ) (h : Lam n ≠ 0) : IsPrimePow n :=
  ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h

lemma Lam_le_cN (u : ℕ) {n : ℕ} (hn : n ∈ Icc 1 u) : Lam n ≤ cN (u : ℝ) n := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast h1
  have : min 1 ((u : ℝ) / n) = 1 :=
    min_eq_left ((one_le_div hnpos).2 (by exact_mod_cast h2))
  unfold cN Lam
  rw [this, mul_one]

lemma sP_Lam_le (u N' p : ℕ) (hN : u ≤ N') : sP Lam u p ≤ sP (cN (u : ℝ)) N' p := by
  unfold sP
  have hsub : (Icc 1 u).filter (fun n => IsPrimePow n ∧ n.minFac = p) ⊆
      (Icc 1 N').filter (fun n => IsPrimePow n ∧ n.minFac = p) :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl hN)
  refine le_trans (Finset.sum_le_sum fun n hn => Lam_le_cN u (Finset.mem_filter.mp hn).1) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => cN_nonneg _ (Nat.cast_nonneg u) n)

lemma RR_Lam_le (u N' m₀ : ℕ) (hN : u ≤ N') : RR Lam m₀ u ≤ RR (cN (u : ℝ)) m₀ N' := by
  unfold RR
  have hsub : (Icc 1 u).filter
        (fun n => IsPrimePow n ∧ (Even (n.factorization n.minFac) ∨ n.minFac ∣ m₀)) ⊆
      (Icc 1 N').filter
        (fun n => IsPrimePow n ∧ (Even (n.factorization n.minFac) ∨ n.minFac ∣ m₀)) :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl hN)
  refine le_trans (Finset.sum_le_sum fun n hn => Lam_le_cN u (Finset.mem_filter.mp hn).1) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => cN_nonneg _ (Nat.cast_nonneg u) n)

lemma sum_Lam_le (u N' : ℕ) (hN : u ≤ N') :
    ∑ n ∈ Icc 1 u, Lam n ≤ ∑ n ∈ Icc 1 N', cN (u : ℝ) n := by
  refine le_trans (Finset.sum_le_sum fun n hn => Lam_le_cN u hn) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hN)
    (fun n _ _ => cN_nonneg _ (Nat.cast_nonneg u) n)

lemma sum_sP_sq_Lam_le (u N' : ℕ) (hN : u ≤ N') :
    ∑ p ∈ (Icc 1 u).filter Nat.Prime, sP Lam u p ^ 2 ≤
      ∑ p ∈ (Icc 1 N').filter Nat.Prime, sP (cN (u : ℝ)) N' p ^ 2 := by
  have hsub : (Icc 1 u).filter Nat.Prime ⊆ (Icc 1 N').filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl hN)
  refine le_trans (Finset.sum_le_sum fun p _ => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => sq_nonneg _))
  exact pow_le_pow_left₀ (Pairs.sP_nonneg Lam_nonneg u p) (sP_Lam_le u N' p hN) 2

/-- Mean square of `Θ_q(u) = ∑_{n ≤ u} Λ(n) κ(n) (n/q)` over a family of primes. -/
theorem theta_meansq : ∃ C x₀ : ℝ, 0 < C ∧ ∀ u : ℕ, x₀ ≤ (u : ℝ) →
    ∀ (PP : Finset ℕ) (m₀ a₀ : ℕ) (y η : ℝ) (κ : ℕ → ℂ) (ns0 : ℕ),
      8 ∣ m₀ → a₀.Coprime m₀ → (∀ n, ‖κ n‖ ≤ 1) → 1 ≤ y →
      (∀ p : ℕ, p.Prime → p ∣ m₀ → p ≤ ⌊(u : ℝ) ^ 400⌋₊ → (p : ℝ) ≤ y) →
      (∀ q ∈ PP, q.Prime ∧ q % m₀ = a₀ % m₀ ∧ u * u < q) → 0 ≤ η →
      (∀ s : ℕ, 1 < s → Odd s → Squarefree s → s.Coprime m₀ → s ≤ u ^ 2 → s ≠ ns0 →
        |∑ q ∈ PP, (jacobiSym (q : ℤ) s : ℝ)| ≤ η * (PP.card : ℝ)) →
      (∑ q ∈ PP,
          ‖∑ n ∈ Icc 1 u, ((Lam n : ℝ) : ℂ) * κ n * ((jacobiSym (n : ℤ) q : ℤ) : ℂ)‖ ^ 2) ≤
        C * ((u : ℝ) * Real.log u + y ^ 2 * Real.log u ^ 2 + η * ((u : ℝ) * Real.log u) ^ 2)
          * (PP.card : ℝ) := by
  obtain ⟨C1, x1, h1⟩ := sum_cN_le
  obtain ⟨C2, x2, h2⟩ := exists_primePowerSum_le
  obtain ⟨C3, x3, h3⟩ := RR_cN_le
  obtain ⟨C4, x4, h4⟩ := sum_sP_sq_le
  refine ⟨|C4| + 4 * C3 ^ 2 + 3 * C2 ^ 2 + C1 ^ 2 + 1,
    max (max x1 x2) (max (max x3 x4) (Real.exp 1)), by positivity, ?_⟩
  intro u hu PP m₀ a₀ y η κ ns0 h8 hcop hκ hy hsm hbig hη hns0
  simp only [max_le_iff] at hu
  obtain ⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩, hxe⟩ := hu
  set x : ℝ := (u : ℝ) with hx
  have hx1' : (1 : ℝ) ≤ x := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hxe
  have hL1 : 1 ≤ Real.log x := dA_one_le_log_of_exp_le hxe
  have hPc : (0 : ℝ) ≤ (PP.card : ℝ) := Nat.cast_nonneg _
  set N' := ⌊x ^ 400⌋₊ with hN'
  have huN : u ≤ N' := by
    rw [hN']
    apply Nat.le_floor
    calc ((u : ℕ) : ℝ) = x ^ 1 := by rw [pow_one]
      _ ≤ x ^ 400 := pow_le_pow_right₀ hx1' (by norm_num)
  obtain ⟨nstar, hns1, hns⟩ : ∃ nstar : ℕ, 1 < nstar ∧ ∀ s : ℕ, 1 < s → Odd s → Squarefree s →
      s.Coprime m₀ → s ≤ u ^ 2 → s ≠ nstar →
      |∑ q ∈ PP, (jacobiSym (q : ℤ) s : ℝ)| ≤ η * (PP.card : ℝ) := by
    by_cases hc : 1 < ns0
    · exact ⟨ns0, hc, hns0⟩
    · exact ⟨2, by norm_num, fun s hs1 hs2 hs3 hs4 hs5 _ => hns0 s hs1 hs2 hs3 hs4 hs5 (by omega)⟩
  have hl0 : 0 ≤ Real.log x := by linarith
  have hB : ∀ p, sP Lam u p ≤ |C2| * Real.log x := fun p =>
    (sP_Lam_le u N' p huN).trans
      ((h2 x hx2 p).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hl0))
  have main := meansq_abstract PP m₀ a₀ u h8 hcop Lam Lam_nonneg Lam_primePow κ hκ hbig η hη
    nstar hns1 hns (|C2| * Real.log x) hB
  refine main.trans (mul_le_mul_of_nonneg_right ?_ hPc)
  -- the four diagonal quantities
  have hSd : ∑ p ∈ (Icc 1 u).filter Nat.Prime, sP Lam u p ^ 2 ≤ |C4| * (x * Real.log x) := by
    refine (sum_sP_sq_Lam_le u N' huN).trans ((h4 x hx4).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hR0 : 0 ≤ RR Lam m₀ u := RR_nonneg Lam Lam_nonneg _ _
  have hsq0 : 0 ≤ Real.sqrt x + y * Real.log x := by positivity
  have hR : RR Lam m₀ u ≤ |C3| * (Real.sqrt x + y * Real.log x) :=
    (RR_Lam_le u N' m₀ huN).trans ((h3 x hx3 m₀ y hy hsm).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hsq0))
  have hS0 : 0 ≤ ∑ n ∈ Icc 1 u, Lam n := Finset.sum_nonneg fun n _ => Lam_nonneg n
  have hS : ∑ n ∈ Icc 1 u, Lam n ≤ |C1| * (x * Real.log x) := by
    refine (sum_Lam_le u N' huN).trans ((h1 x hx1).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  set L := Real.log x with hLdef
  set R := RR Lam m₀ u with hRdef
  set S := ∑ n ∈ Icc 1 u, Lam n with hSdef
  set Sd := ∑ p ∈ (Icc 1 u).filter Nat.Prime, sP Lam u p ^ 2 with hSddef
  have hxL : 0 ≤ x * L := by positivity
  have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  have hR2 : R ^ 2 ≤ 2 * C3 ^ 2 * (x + y ^ 2 * L ^ 2) := by
    have h := pow_le_pow_left₀ hR0 hR 2
    have h' : (|C3| * (Real.sqrt x + y * L)) ^ 2 ≤ 2 * C3 ^ 2 * (x + y ^ 2 * L ^ 2) := by
      rw [mul_pow, sq_abs]
      have : (Real.sqrt x + y * L) ^ 2 ≤ 2 * (x + y ^ 2 * L ^ 2) := by
        nlinarith [sq_nonneg (Real.sqrt x - y * L)]
      nlinarith [sq_nonneg C3]
    exact h.trans h'
  have hBB : (|C2| * L) ^ 2 ≤ C2 ^ 2 * (x * L) := by
    rw [mul_pow, sq_abs]
    have hLx : L ≤ x := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < x)
      linarith
    have : L ^ 2 ≤ x * L := by nlinarith
    nlinarith [sq_nonneg C2]
  have hBR : 2 * (|C2| * L) * R ≤ (|C2| * L) ^ 2 + R ^ 2 := by
    nlinarith [sq_nonneg (|C2| * L - R)]
  have hS2 : η * S ^ 2 ≤ C1 ^ 2 * (η * (x * L) ^ 2) := by
    have h := pow_le_pow_left₀ hS0 hS 2
    rw [mul_pow, sq_abs] at h
    nlinarith [mul_le_mul_of_nonneg_left h hη]
  have hxxL : x ≤ x * L := by nlinarith
  have hy2 : 0 ≤ y ^ 2 * L ^ 2 := by positivity
  have hηt : 0 ≤ η * (x * L) ^ 2 := by positivity
  have hC3 : 0 ≤ C3 ^ 2 := sq_nonneg _
  have hC2 : 0 ≤ C2 ^ 2 := sq_nonneg _
  have hC1 : 0 ≤ C1 ^ 2 := sq_nonneg _
  have hC4 : 0 ≤ |C4| := abs_nonneg _
  have e1 : 2 * C3 ^ 2 * (x + y ^ 2 * L ^ 2) ≤ 2 * C3 ^ 2 * (x * L + y ^ 2 * L ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  nlinarith [mul_nonneg hC3 hxL, mul_nonneg hC2 hxL, mul_nonneg hC1 hxL, mul_nonneg hC4 hxL,
    mul_nonneg hC3 hy2, mul_nonneg hC2 hy2, mul_nonneg hC1 hy2, mul_nonneg hC4 hy2,
    mul_nonneg hC3 hηt, mul_nonneg hC2 hηt, mul_nonneg hC1 hηt, mul_nonneg hC4 hηt]

end JustRH
