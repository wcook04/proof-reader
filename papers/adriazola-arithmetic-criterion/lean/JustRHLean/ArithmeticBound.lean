import JustRHLean.OneShift

/-!
# JustRH, Section 6: the arithmetic bound and the Riemann hypothesis

Paper 1 states Hypothesis 6.1 as `OneShiftArithmetic`. Theorem 6.2,
`arithmetic_rh`, proves that this hypothesis implies Mathlib's `RiemannHypothesis`.
The proof applies the sparse-sampling lemma (§2), the four-character identity (§4),
and the excess bound at one shift (§5). `CheckPaper1.lean` checks the theorem's
type and its dependence on propositional extensionality, classical choice and quotient soundness.
-/

noncomputable section

namespace JustRH

attribute [local instance] Classical.propDecidable

/-- `ℬ = N_T a (1 + m²/k) + 2 n m² b x^ε`, with `a = x b`, `b = exp(x^ε)` and `n = 2^e`. -/
def calB (ε x : ℝ) (e m k NT : ℕ) : ℝ :=
  NT * (x * Real.exp (x ^ ε)) * (1 + (m : ℝ) ^ 2 / k) +
    2 * 2 ^ e * (m : ℝ) ^ 2 * Real.exp (x ^ ε) * x ^ ε

/-- The data of `hyp:one-shift-arithmetic` at one mesh point `x`: ranks with
`eq:arithmetic-ranks`, a set `T₂` with `N₂ ≥ n x^{-ε}`, a weight set `T` with the bounds of
`lem:weight-count`, and a shift, weights and nodes with `eq:weight-ranges` and
`eq:arithmetic-bound`. -/
def MeshPoint (ε : ℝ) (q d : ℕ) [Fact q.Prime] [Fact d.Prime] (x : ℝ) : Prop :=
  ∃ e : ℕ, IsLeastPowTwoExp e (x ^ (2 + 8 * ε)) ∧
  ∃ m k : ℕ, x ^ (1 / 2 - ε) ≤ m ∧ (m : ℝ) ≤ x ^ (1 / 2 + ε / 2) ∧ x * m ≤ k ∧
  ∃ T₂ T : Finset (AuxH e), (2 : ℝ) ^ e * x ^ (-ε) ≤ T₂.card ∧ WeightCount ε x T₂ T ∧
  ∃ (u₀ : AuxH e) (a : AuxH e → ℝ) (w : Fin m → AuxGal e → ℝ),
    WeightRanges ε x T₂ T u₀ a w ∧
    excess q d e T a w ≤ x ^ (5 * ε) * calB ε x e m k T.card

/-- `hyp:one-shift-arithmetic` (open input B). -/
def OneShiftArithmetic : Prop :=
  ∀ ε₀ > 0, ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧ ε < 1 / 52 ∧
    ∃ J K κ : ℝ, 3 / 2 ≤ J ∧ 0 < K ∧ 0 < κ ∧ κ < 1 ∧
      ∀ Y₀ : ℝ, ∃ Y ≥ Y₀, ∃ (U : ℝ) (q d : ℕ) (_ : Fact q.Prime) (_ : Fact d.Prime),
        FieldWindowAt ε J U q d ∧ U ≤ Y ∧ Y ^ (3 / 2 : ℝ) ≤ U ^ J ∧
        ∃ (ν : ℕ) (x : ℕ → ℝ), x 0 = Y ∧ x ν = Y ^ (3 / 2 : ℝ) ∧
          (∀ i < ν, x i < x (i + 1) ∧ x (i + 1) - x i ≤ K * x i ^ (1 - κ)) ∧
          ∀ i ≤ ν, MeshPoint ε q d (x i)

/-! ## The earlier numbered results that the proof of `thm:arithmetic-rh` uses -/

/-- The statement of `lem:sparse-sampling` (§2), as in `JustRH.sparse_sampling`. -/
def SparseSamplingStatement : Prop :=
  ∀ (θ lam κ C K : ℝ), 0 ≤ θ → θ < 1 → 1 < lam → 0 < κ → κ < 1 → 0 < C → 0 < K →
    (∀ Y₀ : ℝ, ∃ Y ≥ Y₀, ∃ (ν : ℕ) (x : ℕ → ℝ),
      x 0 = Y ∧ x ν = Y ^ lam ∧
      (∀ i < ν, x i < x (i + 1) ∧ x (i + 1) - x i ≤ K * x i ^ (1 - κ)) ∧
      (∀ i ≤ ν, G (x i) ≤ C * x i ^ θ)) →
    ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re ≤ θ

/-- The statement of `prop:one-shift` (§5), as in `JustRH.one_shift`. -/
def OneShiftStatement : Prop :=
  ∀ ε J : ℝ, 0 < ε → ε < 1 / 52 → 1 < J →
    ∀ η > 0, ∃ X₀ : ℝ, ∀ (U : ℝ) (q d : ℕ) (_ : Fact q.Prime) (_ : Fact d.Prime),
      FieldWindowAt ε J U q d → ∀ x ∈ Set.Icc U (U ^ J), X₀ ≤ x →
      ∀ e : ℕ, IsLeastPowTwoExp e (x ^ (2 + 8 * ε)) →
      ∀ T₂ T : Finset (AuxH e), (2 : ℝ) ^ e * x ^ (-ε) ≤ T₂.card → WeightCount ε x T₂ T →
      ∀ (u₀ : AuxH e) (m : ℕ), 1 ≤ m → ∀ (a : AuxH e → ℝ) (w : Fin m → AuxGal e → ℝ),
        WeightRanges ε x T₂ T u₀ a w →
        |excess q d e T a w / Qnorm ε x m T₂ T -
          4 * ∑ h : AuxH e, Fy q d e x (Multiplicative.ofAdd 1, 1, h)| ≤ η

/-! ## The pointwise calculation in the proof of `thm:arithmetic-rh` -/

/-- `ℬ/Q = (2x/δ₂)(1/m + m/k) + 4 n m x^ε / (N_T δ₂)` and its bound, in abstract form. -/
lemma calB_div_le {x b n N₂ NT m k P R M1 M2 : ℝ} (hx : 0 < x) (hb : 0 < b) (hn : 0 < n)
    (hN₂ : 0 < N₂) (hNT : 0 < NT) (hm : 0 < m) (hk : 0 < k) (hP : 0 < P) (hR : 0 < R)
    (hM1 : 0 < M1) (h1 : n / P ≤ N₂) (h2 : n / (2 * R) ≤ NT) (h3 : M1 ≤ m) (h4 : m ≤ M2)
    (h5 : x * m ≤ k) :
    (NT * (x * b) * (1 + m ^ 2 / k) + 2 * n * m ^ 2 * b * P) / (NT * m * b * (N₂ / n) / 2) ≤
      2 * x * P / M1 + 2 * P + 8 * R * M2 * P ^ 2 := by
  have e : (NT * (x * b) * (1 + m ^ 2 / k) + 2 * n * m ^ 2 * b * P) / (NT * m * b * (N₂ / n) / 2) =
      2 * x * (n / N₂) * (1 / m + m / k) + 4 * (n / NT) * (n / N₂) * m * P := by
    field_simp
    ring
  rw [e]
  have a1 : n / N₂ ≤ P := by
    rw [div_le_iff₀ hN₂]; rw [div_le_iff₀ hP] at h1; linarith
  have a2 : n / NT ≤ 2 * R := by
    rw [div_le_iff₀ hNT]; rw [div_le_iff₀ (by positivity)] at h2; linarith
  have a3 : 1 / m ≤ 1 / M1 := one_div_le_one_div_of_le hM1 h3
  have a4 : m / k ≤ 1 / x := by rw [div_le_div_iff₀ hk hx]; linarith
  have hM2 : 0 < M2 := hm.trans_le h4
  calc 2 * x * (n / N₂) * (1 / m + m / k) + 4 * (n / NT) * (n / N₂) * m * P
      ≤ 2 * x * P * (1 / M1 + 1 / x) + 4 * (2 * R) * P * M2 * P := by gcongr
    _ = 2 * x * P / M1 + 2 * P + 8 * R * M2 * P ^ 2 := by field_simp; ring

/-- The exponents `1/2 + 7ε`, `6ε`, `1/2 + 61ε/8` and `1/2 + ε` are at most `1/2 + 8ε`. -/
lemma mesh_exponents {ε x : ℝ} (hε : 0 < ε) (hx : 1 ≤ x) :
    x ^ (5 * ε) * (2 * x * x ^ ε / x ^ (1 / 2 - ε) + 2 * x ^ ε +
        8 * x ^ (ε / 8) * x ^ (1 / 2 + ε / 2) * (x ^ ε) ^ 2) + 1 + 3 * x ^ (1 / 2 + ε) ≤
      16 * x ^ (1 / 2 + 8 * ε) := by
  have hx0 : 0 < x := by linarith
  have le : ∀ a : ℝ, a ≤ 1 / 2 + 8 * ε → x ^ a ≤ x ^ (1 / 2 + 8 * ε) := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hx ha
  have e1 : x ^ (5 * ε) * (x * x ^ ε / x ^ (1 / 2 - ε)) = x ^ (1 / 2 + 7 * ε) := by
    rw [show x * x ^ ε = x ^ (1 + ε) by rw [Real.rpow_add hx0, Real.rpow_one],
      ← Real.rpow_sub hx0, ← Real.rpow_add hx0]
    congr 1; ring
  have e2 : x ^ (5 * ε) * x ^ ε = x ^ (6 * ε) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have e3 : x ^ (5 * ε) * (x ^ (ε / 8) * x ^ (1 / 2 + ε / 2) * (x ^ ε) ^ 2) =
      x ^ (1 / 2 + 61 * ε / 8) := by
    rw [sq, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1; ring
  have h1 := le (1 / 2 + 7 * ε) (by linarith)
  have h2 := le (6 * ε) (by linarith)
  have h3 := le (1 / 2 + 61 * ε / 8) (by linarith)
  have h4 := le (1 / 2 + ε) (by linarith)
  have h5 : (1 : ℝ) ≤ x ^ (1 / 2 + 8 * ε) := Real.one_le_rpow hx (by linarith)
  have split : x ^ (5 * ε) * (2 * x * x ^ ε / x ^ (1 / 2 - ε) + 2 * x ^ ε +
        8 * x ^ (ε / 8) * x ^ (1 / 2 + ε / 2) * (x ^ ε) ^ 2) =
      2 * (x ^ (5 * ε) * (x * x ^ ε / x ^ (1 / 2 - ε))) + 2 * (x ^ (5 * ε) * x ^ ε) +
        8 * (x ^ (5 * ε) * (x ^ (ε / 8) * x ^ (1 / 2 + ε / 2) * (x ^ ε) ^ 2)) := by ring
  rw [split, e1, e2, e3]
  linarith

/-- A strictly increasing mesh is monotone. -/
lemma mesh_mono {ν : ℕ} {x : ℕ → ℝ} (h : ∀ i < ν, x i < x (i + 1)) :
    ∀ j i : ℕ, i + j ≤ ν → x i ≤ x (i + j) := by
  intro j
  induction j with
  | zero => intro i _; simp
  | succ j ih =>
    intro i hij
    exact (ih i (by omega)).trans (by rw [← add_assoc]; exact (h (i + j) (by omega)).le)

/-- The pointwise bound in the proof of `thm:arithmetic-rh`: at a mesh point `x ≥ 2` of a
window on which `prop:field-window` holds, and where the error of `prop:one-shift` is at most
`1`, one has `G(x) ≤ 16 x^{1/2 + 8ε}`. -/
lemma G_le_of_meshPoint {ε J U x : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 52) {q d : ℕ}
    [Fact q.Prime] [Fact d.Prime] (hFW : FieldWindowAt ε J U q d) (hxU : x ∈ Set.Icc U (U ^ J))
    (hx2 : 2 ≤ x) {X₀ : ℝ} (hX₀ : X₀ ≤ x)
    (hone : ∀ (U : ℝ) (q d : ℕ) (_ : Fact q.Prime) (_ : Fact d.Prime),
      FieldWindowAt ε J U q d → ∀ x ∈ Set.Icc U (U ^ J), X₀ ≤ x →
      ∀ e : ℕ, IsLeastPowTwoExp e (x ^ (2 + 8 * ε)) →
      ∀ T₂ T : Finset (AuxH e), (2 : ℝ) ^ e * x ^ (-ε) ≤ T₂.card → WeightCount ε x T₂ T →
      ∀ (u₀ : AuxH e) (m : ℕ), 1 ≤ m → ∀ (a : AuxH e → ℝ) (w : Fin m → AuxGal e → ℝ),
        WeightRanges ε x T₂ T u₀ a w →
        |excess q d e T a w / Qnorm ε x m T₂ T -
          4 * ∑ h : AuxH e, Fy q d e x (Multiplicative.ofAdd 1, 1, h)| ≤ 1)
    (hmp : MeshPoint ε q d x) : G x ≤ 16 * x ^ (1 / 2 + 8 * ε) := by
  have hFW' := hFW
  obtain ⟨hqd, hwin, hlarge⟩ := hFW
  obtain ⟨e, he, m, k, hm1, hm2, hk, T₂, T, hT₂, hWC, u₀, a, w, hWR, hD⟩ := hmp
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  -- positivity of the parameters
  have hM1 : 0 < x ^ (1 / 2 - ε) := Real.rpow_pos_of_pos hx0 _
  have hm0 : (0 : ℝ) < m := hM1.trans_le hm1
  have hm : 1 ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at hm0)
  have hk0 : (0 : ℝ) < k := (mul_pos hx0 hm0).trans_le hk
  have hn0 : (0 : ℝ) < 2 ^ e := by positivity
  have hP : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 _
  have hR : 0 < x ^ (ε / 8) := Real.rpow_pos_of_pos hx0 _
  have hb : 0 < Real.exp (x ^ ε) := Real.exp_pos _
  have hN₂ : (0 : ℝ) < T₂.card :=
    (mul_pos hn0 (Real.rpow_pos_of_pos hx0 _)).trans_le hT₂
  obtain ⟨hTlo, hThi, hTs⟩ := hWC
  have hNT : (0 : ℝ) < T.card :=
    (by positivity : (0 : ℝ) < x ^ (-(ε / 8)) * 2 ^ e / 2).trans_le hTlo
  have he1 : 1 ≤ e := by
    by_contra h0
    have : e = 0 := by omega
    subst this
    have h1 : x ^ (2 + 8 * ε) ≤ 1 := by simpa using he.1
    have h2 : 1 < x ^ (2 + 8 * ε) := Real.one_lt_rpow (by linarith) (by linarith)
    linarith
  -- `prop:one-shift` and `eq:field-projection`
  have hos := hone U q d inferInstance inferInstance hFW' x hxU hX₀ e he T₂ T hT₂
    ⟨hTlo, hThi, hTs⟩ u₀ m hm a w hWR
  have hproj := field_projection q d e hqd he1 x
  obtain ⟨hq, hd, hqd'⟩ := hwin x hxU
  have r1 := (Complex.abs_re_le_norm (Geta (chiNeg q) x)).trans hq
  have r2 := (Complex.abs_re_le_norm (Geta (chiNeg d) x)).trans hd
  have r3 := (Complex.abs_re_le_norm (Geta (chiNegProd q d) x)).trans hqd'
  have hG : G x ≤ excess q d e T a w / Qnorm ε x m T₂ T + 1 + 3 * x ^ (1 / 2 + ε) := by
    have := abs_le.1 hos
    have := abs_le.1 r1
    have := abs_le.1 r2
    have := abs_le.1 r3
    linarith
  -- `ℬ / Q`
  have hQ : 0 < Qnorm ε x m T₂ T := by unfold Qnorm; positivity
  have hDQ : excess q d e T a w / Qnorm ε x m T₂ T ≤
      x ^ (5 * ε) * (calB ε x e m k T.card / Qnorm ε x m T₂ T) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hD hQ.le
  have hBQ : calB ε x e m k T.card / Qnorm ε x m T₂ T ≤
      2 * x * x ^ ε / x ^ (1 / 2 - ε) + 2 * x ^ ε +
        8 * x ^ (ε / 8) * x ^ (1 / 2 + ε / 2) * (x ^ ε) ^ 2 := by
    unfold calB Qnorm
    refine calB_div_le hx0 hb hn0 hN₂ hNT hm0 hk0 hP hR hM1 ?_ ?_ hm1 hm2 hk
    · rw [div_eq_mul_inv, ← Real.rpow_neg hx0.le]; exact hT₂
    · rw [Real.rpow_neg hx0.le] at hTlo
      calc (2 : ℝ) ^ e / (2 * x ^ (ε / 8)) = (x ^ (ε / 8))⁻¹ * 2 ^ e / 2 := by field_simp
        _ ≤ T.card := hTlo
  have h5 : 0 ≤ x ^ (5 * ε) := (Real.rpow_pos_of_pos hx0 _).le
  have := mul_le_mul_of_nonneg_left hBQ h5
  have := mesh_exponents hε hx1
  linarith

/-! ## `thm:arithmetic-rh` -/

/-- Under `hyp:one-shift-arithmetic`, every zero of `ζ` other than the trivial zeros and
`s = 1` has real part at most `1/2`. -/
theorem re_le_half_of_inputs (hSS : SparseSamplingStatement) (hOS : OneShiftStatement)
    (h : OneShiftArithmetic) {s : ℂ} (hs : riemannZeta s = 0)
    (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) (hs1 : s ≠ 1) : s.re ≤ 1 / 2 := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hεδ, hε', J, K, κ, hJ, hK, hκ0, hκ1, hY⟩ := h (δ / 8) (by positivity)
  obtain ⟨X₀, hX₀⟩ := hOS ε J hε hε' (by linarith) 1 one_pos
  have key := hSS (1 / 2 + 8 * ε) (3 / 2) κ 16 K (by linarith) (by linarith)
    (by norm_num) hκ0 hκ1 (by norm_num) hK ?_ s hs htriv hs1
  · linarith
  intro Y₀
  obtain ⟨Y, hYge, U, q, d, hq, hd, hFW, hUY, hYU, ν, x, hx0, hxν, hstep, hmesh⟩ :=
    hY (max Y₀ (max X₀ 2))
  have hY2 : 2 ≤ Y := (le_max_right _ _).trans ((le_max_right _ _).trans hYge)
  have hYX : X₀ ≤ Y := (le_max_left _ _).trans ((le_max_right _ _).trans hYge)
  refine ⟨Y, (le_max_left _ _).trans hYge, ν, x, hx0, hxν, hstep, fun i hi => ?_⟩
  have hmono := mesh_mono (fun i hi => (hstep i hi).1)
  have hlo : Y ≤ x i := by
    have := hmono i 0 (by omega); rwa [zero_add, hx0] at this
  have hhi : x i ≤ Y ^ (3 / 2 : ℝ) := by
    have := hmono (ν - i) i (by omega)
    rwa [show i + (ν - i) = ν by omega, hxν] at this
  exact G_le_of_meshPoint hε hε' hFW ⟨hUY.trans hlo, hhi.trans hYU⟩ (hY2.trans hlo)
    (hYX.trans hlo) hX₀ (hmesh i hi)

/-- `thm:arithmetic-rh` from the statements of `lem:sparse-sampling` and `prop:one-shift`:
with these two, `hyp:one-shift-arithmetic` implies the Riemann hypothesis. -/
theorem arithmetic_rh_of_inputs (hSS : SparseSamplingStatement) (hOS : OneShiftStatement)
    (h : OneShiftArithmetic) : RiemannHypothesis := by
  unfold RiemannHypothesis
  intro s hs htriv hs1
  have h1 := re_le_half_of_inputs hSS hOS h hs htriv hs1
  have hre_pos : 0 < s.re := by
    by_contra hle
    push Not at hle
    exact htriv ((riemannZeta_eq_zero_iff_of_re_nonpos hle).mp hs)
  have hnat : ∀ n : ℕ, s ≠ -n := by
    intro n hn
    have hre : s.re = -(n : ℝ) := by rw [hn]; simp
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hzero' : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_one_sub hnat hs1, hs, mul_zero]
  have hne' : 1 - s ≠ 1 := by
    intro h1
    have hs0 : s = 0 := by linear_combination -h1
    rw [hs0] at hre_pos
    simp at hre_pos
  have htriv' : ¬∃ n : ℕ, 1 - s = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have hre : (1 - s).re = -2 * ((n : ℝ) + 1) := by rw [hn]; simp
    rw [Complex.sub_re, Complex.one_re] at hre
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h2 := re_le_half_of_inputs hSS hOS h hzero' htriv' hne'
  rw [Complex.sub_re, Complex.one_re] at h2
  exact le_antisymm h1 (by linarith)

/-- `thm:arithmetic-rh` with sparse sampling as the explicit §2 input. The proof calls
`one_shift`. -/
theorem arithmetic_rh_of_sparse_sampling (hSS : SparseSamplingStatement)
    (h : OneShiftArithmetic) : RiemannHypothesis :=
  arithmetic_rh_of_inputs hSS one_shift h

/-- `thm:arithmetic-rh` from two results of §2, `eq:sampling-psi` (case `Θ < 1`) and
`thm:window-criterion`, as explicit hypotheses. -/
theorem arithmetic_rh_of_psi_and_window (hψ : SamplingPsiInput) (hW : WindowCriterionStatement)
    (h : OneShiftArithmetic) : RiemannHypothesis :=
  arithmetic_rh_of_sparse_sampling (sparse_sampling_of_inputs hψ hW) h

/-- `thm:arithmetic-rh` from `eq:sampling-psi` (case `Θ < 1`) and the pole expansion
`eq:coefficient-poles`, as explicit hypotheses. -/
theorem arithmetic_rh_of_psi_and_poles (hψ : SamplingPsiInput) (hP : PoleCoefficientInput)
    (h : OneShiftArithmetic) : RiemannHypothesis :=
  arithmetic_rh_of_psi_and_window hψ (window_criterion_of_poleInput hP) h

/-- `thm:arithmetic-rh` from two results of §2 as explicit hypotheses:
`eq:sampling-psi` in the case `Θ < 1`, and the expansion `eq:coefficient-poles` in the form
`ZetaTaylorInput`. -/
theorem arithmetic_rh_of_psi_and_zetaTaylor (hψ : SamplingPsiInput) (hZ : ZetaTaylorInput)
    (h : OneShiftArithmetic) : RiemannHypothesis :=
  arithmetic_rh_of_psi_and_poles hψ (poleCoefficientInput_of_zetaTaylor hZ) h

/-- `thm:arithmetic-rh` from `eq:sampling-psi` in the case `Θ < 1` as an explicit hypothesis. -/
theorem arithmetic_rh_of_psi (hψ : SamplingPsiInput) (h : OneShiftArithmetic) :
    RiemannHypothesis :=
  arithmetic_rh_of_psi_and_zetaTaylor hψ zeta_taylor h

/-- `thm:arithmetic-rh` from the truncated explicit formula at half-integers and the zero count in
unit intervals of heights, as explicit hypotheses. -/
theorem arithmetic_rh_of_explicit_formula (hE : ExplicitFormulaInput) (hU : UnitZeroCountInput)
    (h : OneShiftArithmetic) : RiemannHypothesis :=
  arithmetic_rh_of_psi (samplingPsiInput_of_explicit_formula_and_count hE hU) h

/-- JustRH §6, `thm:arithmetic-rh`: `hyp:one-shift-arithmetic` implies the Riemann
hypothesis. The proof calls `sparse_sampling`. Every result on this path is proved, so
`hyp:one-shift-arithmetic` is the sole hypothesis. -/
theorem arithmetic_rh (h : OneShiftArithmetic) : RiemannHypothesis :=
  arithmetic_rh_of_sparse_sampling sparse_sampling h

end JustRH
