import Mathlib
import JustRHLean.WindowAbel
import JustRHLean.MeanSquareCutoff
import JustRHLean.Upstream.Formalism.GL3MeanSquares.HookFormulaTorsion.WeightedVonMangoldtSumIdentity

/-!
# The window bound over a family of prime moduli

Long manuscript, Proposition 5.6 (`window`), for the twists `tw θ q` of a fixed character `θ` by
the quadratic characters of the primes `q` of a family `PP`.

* `window_single`: for one `q`, the anchor bound at the top `X` of the window (smoothed sum plus
  the tail given by `BoxTailHyp`) and the bound `W_q ≤ Y^{2τ}/64` give
  `‖G_χ(y)‖ ≤ y^{1/2+τ}/2` for every `y ∈ [Y, X]`, `χ = tw θ q`.
* `anchor_count`: Markov's inequality for the smoothed sums at the anchor.
* `window_count`: the mean of `W_q` over the family, from `theta_meansq`, and Markov's inequality.

The same `q` works for every `y` in the window: `W_q` is one number attached to `q`.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

noncomputable section

namespace JustRH

open Finset Classical
open Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds
open Formalism.HermitianLattices.ZeroFreeRegionGL2
open ArithmeticFunction (vonMangoldt)

/-- The smoothed sum at the anchor (norm). -/
def SSn {t : ℕ} (θ : DirichletCharacter ℂ t) (x : ℝ) (q : ℕ) : ℝ :=
  ‖∑ n ∈ Icc 1 ⌊x ^ 400⌋₊,
    ((cN x n : ℝ) : ℂ) * θ (n : ZMod t) * ((jacobiSym (n : ℤ) q : ℤ) : ℂ)‖

/-- `Θ_q(u) = ∑_{n ≤ u} Λ(n) θ(n) (n/q)`. -/
def ThetaQ {t : ℕ} (θ : DirichletCharacter ℂ t) (q u : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 u, ((Lam n : ℝ) : ℂ) * θ (n : ZMod t) * ((jacobiSym (n : ℤ) q : ℤ) : ℂ)

/-- `W_q = ∑_{⌊Y⌋ ≤ n ≤ ⌊X⌋} ‖Θ_q(n)‖² / n²`. -/
def Wq {t : ℕ} (θ : DirichletCharacter ℂ t) (Y X : ℝ) (q : ℕ) : ℝ :=
  ∑ n ∈ Icc ⌊Y⌋₊ ⌊X⌋₊, ‖ThetaQ θ q n‖ ^ 2 / (n : ℝ) ^ 2

lemma Wq_nonneg {t : ℕ} (θ : DirichletCharacter ℂ t) (Y X : ℝ) (q : ℕ) : 0 ≤ Wq θ Y X q :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- The coefficient sequence of `G_χ`. -/
def aSeq {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ((vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod N)

lemma Gchi_eq_smoothF {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (y : ℝ) :
    Gchi χ y = smoothF (aSeq χ) (logDerivLAtOne χ) y := rfl

lemma thetaSum_tw {t : ℕ} (θ : DirichletCharacter ℂ t) (q : ℕ) [Fact q.Prime] (u : ℕ) :
    thetaSum (aSeq (tw θ q)) u = ThetaQ θ q u := by
  unfold thetaSum ThetaQ aSeq Lam
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [twist_evaluation_formula t θ q n, mul_assoc]

/-- The window bound for one modulus. -/
theorem window_single {ε₁ C₂ x₂ X Q Y τ : ℝ} (hBT : BoxTailHyp ε₁ C₂ x₂) (hx2 : x₂ ≤ X)
    (hX1 : 1 ≤ X) (hw1 : X ^ (ε₁ / 6) ≤ Real.log Q) (hw2 : Real.log Q ≤ X ^ (ε₁ / 4))
    (hlast : X ^ ε₁ ≤ X ^ (1 / 2 + τ) / 8) (hY : 2 ≤ Y) (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 2)
    {t : ℕ} [NeZero t] (θ : DirichletCharacter ℂ t) (q : ℕ) [Fact q.Prime]
    (hg : GoodFor Q (tw θ q)) (hne : tw θ q ≠ 1)
    (hS : SSn θ X q ≤ X ^ (1 / 2 + τ) / 8) (hW : Wq θ Y X q ≤ Y ^ (2 * τ) / 64) :
    (∀ y ∈ Set.Icc Y X, ‖Gchi (tw θ q) y‖ ≤ y ^ (1 / 2 + τ) / 2) ∧
      ‖logDerivLAtOne (tw θ q)‖ ≤ C₂ * Real.log X := by
  obtain ⟨t1, t2⟩ := hBT X Q (t * q) (tw θ q) hx2 hw1 hw2 hne hg
  refine ⟨?_, t2⟩
  have hxz : X ≤ X ^ 400 := le_self_pow₀ hX1 (by norm_num)
  have hanchor : ‖smoothF (aSeq (tw θ q)) (logDerivLAtOne (tw θ q)) X‖ ≤ X ^ (1 / 2 + τ) / 4 := by
    rw [← Gchi_eq_smoothF, finite_splitting_of_group (t * q) (tw θ q) X (X ^ 400) (by linarith) hxz]
    have hSz : ‖Sz (tw θ q) X (X ^ 400)‖ = SSn θ X q := by
      unfold Sz SSn
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      rw [twist_evaluation_formula t θ q n, mul_assoc]
    calc ‖- Sz (tw θ q) X (X ^ 400) - (X : ℂ) * tailL (tw θ q) (X ^ 400)‖
        ≤ ‖- Sz (tw θ q) X (X ^ 400)‖ + ‖(X : ℂ) * tailL (tw θ q) (X ^ 400)‖ := norm_sub_le _ _
      _ ≤ X ^ (1 / 2 + τ) / 4 := by rw [norm_neg, hSz]; linarith
  have hW' : ∑ n ∈ Icc ⌊Y⌋₊ ⌊X⌋₊, ‖thetaSum (aSeq (tw θ q)) n‖ ^ 2 / (n : ℝ) ^ 2
      ≤ Y ^ (2 * τ) / 64 := by
    refine le_trans (le_of_eq ?_) hW
    unfold Wq
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [thetaSum_tw]
  intro y hy
  rw [Gchi_eq_smoothF]
  exact window_det (aSeq (tw θ q)) (logDerivLAtOne (tw θ q)) hY hτ0 hτ hanchor hW' y hy

/-- Markov's inequality at the anchor. -/
theorem anchor_count {t : ℕ} (θ : DirichletCharacter ℂ t) (PP : Finset ℕ) {x V T : ℝ} (hT : 0 < T)
    (hms : (∑ q ∈ PP, ‖∑ n ∈ Icc 1 ⌊x ^ 400⌋₊,
        ((cN x n : ℝ) : ℂ) * θ (n : ZMod t) * ((jacobiSym (n : ℤ) q : ℤ) : ℂ)‖ ^ 2) ≤
      V * (PP.card : ℝ)) :
    ((PP.filter fun q => T < SSn θ x q).card : ℝ) ≤ V * PP.card / T ^ 2 := by
  have h := markov_count PP (fun q => SSn θ x q ^ 2) (fun q _ => sq_nonneg _) (pow_pos hT 2) hms
  refine le_trans ?_ h
  have hsub : (PP.filter fun q => T < SSn θ x q) ⊆ (PP.filter fun q => T ^ 2 < SSn θ x q ^ 2) := by
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, pow_lt_pow_left₀ hq.2 hT.le (by norm_num)⟩
  exact_mod_cast Finset.card_le_card hsub

/-- The mean of `W_q` over the family and Markov's inequality. `C`, `x₀` are the constants of
`theta_meansq`. -/
theorem window_count {C x₀ : ℝ}
    (hC : ∀ u : ℕ, x₀ ≤ (u : ℝ) →
      ∀ (PP : Finset ℕ) (m₀ a₀ : ℕ) (y η : ℝ) (κ : ℕ → ℂ) (ns0 : ℕ),
      8 ∣ m₀ → a₀.Coprime m₀ → (∀ n, ‖κ n‖ ≤ 1) → 1 ≤ y →
      (∀ p : ℕ, p.Prime → p ∣ m₀ → p ≤ ⌊(u : ℝ) ^ 400⌋₊ → (p : ℝ) ≤ y) →
      (∀ q ∈ PP, q.Prime ∧ q % m₀ = a₀ % m₀ ∧ u * u < q) → 0 ≤ η →
      (∀ s : ℕ, 1 < s → Odd s → Squarefree s → s.Coprime m₀ → s ≤ u ^ 2 → s ≠ ns0 →
        |∑ q ∈ PP, (jacobiSym (q : ℤ) s : ℝ)| ≤ η * (PP.card : ℝ)) →
      (∑ q ∈ PP,
          ‖∑ n ∈ Icc 1 u, ((Lam n : ℝ) : ℂ) * κ n * ((jacobiSym (n : ℤ) q : ℤ) : ℂ)‖ ^ 2) ≤
        C * ((u : ℝ) * Real.log u + y ^ 2 * Real.log u ^ 2 + η * ((u : ℝ) * Real.log u) ^ 2)
          * (PP.card : ℝ))
    (hC0 : 0 ≤ C)
    {t : ℕ} (θ : DirichletCharacter ℂ t) (PP : Finset ℕ) (m₀ a₀ ns0 : ℕ) {Y X y η T : ℝ}
    (hY : x₀ + 2 ≤ Y) (hY2 : 2 ≤ Y) (hYX : Y ≤ X) (h8 : 8 ∣ m₀) (hcop : a₀.Coprime m₀) (hy : 1 ≤ y)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ m₀ → (p : ℝ) ≤ y ∨ X ^ 400 < (p : ℝ))
    (hbig : ∀ q ∈ PP, q.Prime ∧ q % m₀ = a₀ % m₀ ∧ X ^ 2 < (q : ℝ)) (hη : 0 ≤ η)
    (htw : ∀ s : ℕ, 1 < s → Odd s → Squarefree s → s.Coprime m₀ → (s : ℝ) ≤ X ^ 2 → s ≠ ns0 →
      |∑ q ∈ PP, (jacobiSym (q : ℤ) s : ℝ)| ≤ η * (PP.card : ℝ))
    (hT : 0 < T) :
    ((PP.filter fun q => T < Wq θ Y X q).card : ℝ) ≤
      C * (Real.log X * (1 + Real.log X) + y ^ 2 * Real.log X ^ 2 * (2 / (⌊Y⌋₊ : ℝ))
        + η * Real.log X ^ 2 * X) * PP.card / T := by
  refine markov_count PP (fun q => Wq θ Y X q) (fun q _ => Wq_nonneg θ Y X q) hT ?_
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set Lx := Real.log X with hLx
  have hLx0 : 0 ≤ Lx := Real.log_nonneg hX1
  have hPc : (0 : ℝ) ≤ (PP.card : ℝ) := Nat.cast_nonneg _
  have hfloorY : 2 ≤ ⌊Y⌋₊ := Nat.le_floor (by exact_mod_cast hY2)
  -- termwise bound
  have hterm : ∀ n ∈ Icc ⌊Y⌋₊ ⌊X⌋₊, (∑ q ∈ PP, ‖ThetaQ θ q n‖ ^ 2) / (n : ℝ) ^ 2 ≤
      C * (Lx * (1 / (n : ℝ)) + y ^ 2 * Lx ^ 2 * (1 / (n : ℝ) ^ 2) + η * Lx ^ 2) * PP.card := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    have hnX : (n : ℝ) ≤ X := le_trans (by exact_mod_cast hn2) (Nat.floor_le hX0.le)
    have hn2' : 2 ≤ n := le_trans hfloorY hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hx0n : x₀ ≤ (n : ℝ) := by
      have h1 : Y - 1 < (⌊Y⌋₊ : ℝ) := Nat.sub_one_lt_floor Y
      have h2 : ((⌊Y⌋₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    have hln0 : 0 ≤ Real.log n := Real.log_nonneg hn1r
    have hln : Real.log n ≤ Lx := Real.log_le_log hnpos hnX
    have hpow : (n : ℝ) ^ 400 ≤ X ^ 400 := pow_le_pow_left₀ hnpos.le hnX 400
    have key := hC n hx0n PP m₀ a₀ y η (fun m => θ (m : ZMod t)) ns0 h8 hcop
      (fun m => DirichletCharacter.norm_le_one θ _) hy
      (by
        intro p hp hpm hpn
        rcases hsm p hp hpm with h | h
        · exact h
        · exfalso
          have h1 : (p : ℝ) ≤ (⌊(n : ℝ) ^ 400⌋₊ : ℝ) := by exact_mod_cast hpn
          have h2 : (⌊(n : ℝ) ^ 400⌋₊ : ℝ) ≤ (n : ℝ) ^ 400 := Nat.floor_le (by positivity)
          linarith)
      (by
        intro q hq
        obtain ⟨h1, h2, h3⟩ := hbig q hq
        refine ⟨h1, h2, ?_⟩
        have : ((n * n : ℕ) : ℝ) < q := by
          push_cast
          nlinarith
        exact_mod_cast this)
      hη
      (by
        intro s hs1 hs2 hs3 hs4 hs5 hs6
        refine htw s hs1 hs2 hs3 hs4 ?_ hs6
        have : (s : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hs5
        nlinarith)
    have hkey' : (∑ q ∈ PP, ‖ThetaQ θ q n‖ ^ 2) ≤
        C * ((n : ℝ) * Real.log n + y ^ 2 * Real.log n ^ 2 + η * ((n : ℝ) * Real.log n) ^ 2)
          * (PP.card : ℝ) := key
    rw [div_le_iff₀ (by positivity)]
    refine hkey'.trans ?_
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg _
    have e1 : (n : ℝ) * Real.log n ≤ Lx * (1 / (n : ℝ)) * (n : ℝ) ^ 2 := by
      have : Lx * (1 / (n : ℝ)) * (n : ℝ) ^ 2 = Lx * n := by field_simp
      rw [this]; nlinarith
    have e2 : y ^ 2 * Real.log n ^ 2 ≤ y ^ 2 * Lx ^ 2 * (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 := by
      have : y ^ 2 * Lx ^ 2 * (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 = y ^ 2 * Lx ^ 2 := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hln0 hln 2) hy2
    have e3 : η * ((n : ℝ) * Real.log n) ^ 2 ≤ η * Lx ^ 2 * (n : ℝ) ^ 2 := by
      rw [mul_pow]
      have := pow_le_pow_left₀ hln0 hln 2
      have hn2 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hη hn2)]
    have hsum : (n : ℝ) * Real.log n + y ^ 2 * Real.log n ^ 2 + η * ((n : ℝ) * Real.log n) ^ 2 ≤
        (Lx * (1 / (n : ℝ)) + y ^ 2 * Lx ^ 2 * (1 / (n : ℝ) ^ 2) + η * Lx ^ 2) * (n : ℝ) ^ 2 := by
      nlinarith
    calc C * ((n : ℝ) * Real.log n + y ^ 2 * Real.log n ^ 2 + η * ((n : ℝ) * Real.log n) ^ 2)
          * (PP.card : ℝ)
        ≤ C * ((Lx * (1 / (n : ℝ)) + y ^ 2 * Lx ^ 2 * (1 / (n : ℝ) ^ 2) + η * Lx ^ 2) * (n : ℝ) ^ 2)
          * (PP.card : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC0) hPc
      _ = _ := by ring
  -- sum over n
  have hswap : ∑ q ∈ PP, Wq θ Y X q =
      ∑ n ∈ Icc ⌊Y⌋₊ ⌊X⌋₊, (∑ q ∈ PP, ‖ThetaQ θ q n‖ ^ 2) / (n : ℝ) ^ 2 := by
    unfold Wq
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_div]
  rw [hswap]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC0) hPc
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hfX : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX1)
  have s1 : ∑ n ∈ Icc ⌊Y⌋₊ ⌊X⌋₊, (1 : ℝ) / n ≤ 1 + Lx := by
    have hsub : Icc ⌊Y⌋₊ ⌊X⌋₊ ⊆ Icc 1 ⌊X⌋₊ := Finset.Icc_subset_Icc (by omega) le_rfl
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)).trans ?_
    refine (dA_sum_inv_le ⌊X⌋₊ hfX).trans ?_
    have : Real.log (⌊X⌋₊ : ℝ) ≤ Lx :=
      Real.log_le_log (by exact_mod_cast hfX) (Nat.floor_le hX0.le)
    linarith
  have s2 : ∑ n ∈ Icc ⌊Y⌋₊ ⌊X⌋₊, 1 / (n : ℝ) ^ 2 ≤ 2 / (⌊Y⌋₊ : ℝ) :=
    sum_inv_sq_le ⌊Y⌋₊ (by omega) ⌊X⌋₊
  have s3 : ∑ _n ∈ Icc ⌊Y⌋₊ ⌊X⌋₊, η * Lx ^ 2 ≤ η * Lx ^ 2 * X := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcard : ((Icc ⌊Y⌋₊ ⌊X⌋₊).card : ℝ) ≤ X := by
      rw [Nat.card_Icc]
      have h1 : ((⌊X⌋₊ + 1 - ⌊Y⌋₊ : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) := by
        exact_mod_cast (by omega : ⌊X⌋₊ + 1 - ⌊Y⌋₊ ≤ ⌊X⌋₊)
      exact h1.trans (Nat.floor_le hX0.le)
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  have hy2L : 0 ≤ y ^ 2 * Lx ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left s1 hLx0, mul_le_mul_of_nonneg_left s2 hy2L]

end JustRH
