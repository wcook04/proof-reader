import JustRHLean.PsiReduction
import JustRHLean.Upstream.Formalism.PeriodIntegrals.ExplicitFormulaCounts.ExplicitFormula

/-!
# JustRH, Section 2: the two analytic inputs from the upstream source

The released Lean source of Alpöge and Claude (leanprover-community/riemann-hypothesis, revision
`40e56bab`) proves a zero count near every height (`zerosWindow_closed`) and a truncated explicit
formula (`explicitFormula_closed`) for every primitive Dirichlet character. The files under
`JustRHLean/Upstream/` are those proofs. This file specializes both theorems to the trivial
character modulo `1`, where the `L`-function is `ζ`.

* `unitZeroCountInput` : `UnitZeroCountInput`, from the zero count at the heights `±(k + 1)`.
* `explicitFormulaInput` : `ExplicitFormulaInput`, from the explicit formula with cutoff `T = x`.
  The upstream sum has `|Im ρ| < x` and ours has `|Im ρ| ≤ x`. The zero count at the heights `±x`
  bounds the zeros on that boundary.
-/

noncomputable section

namespace JustRH

open Set Filter Topology
open scoped Chebyshev

/-- The trivial character modulo `1`. -/
abbrev chiOne : DirichletCharacter ℂ 1 := 1

lemma chiOne_primitive : chiOne.IsPrimitive := DirichletCharacter.isPrimitive_one_level_one

lemma LFunction_chiOne : DirichletCharacter.LFunction chiOne = riemannZeta :=
  DirichletCharacter.LFunction_modOne_eq

lemma nontrivialZetaZero_iff {ρ : ℂ} :
    NontrivialZetaZero ρ ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 := by
  constructor
  · intro h
    exact ⟨nontrivialZero_re_pos h, nontrivialZero_re_lt_one h, h.1⟩
  · rintro ⟨h0, h1, hz⟩
    refine ⟨hz, ?_, ?_⟩
    · rintro ⟨n, hn⟩
      have hre := congrArg Complex.re hn
      simp at hre
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    · intro h
      rw [h] at h1
      simp at h1

lemma mem_zerosNear {t : ℝ} {ρ : ℂ} :
    ρ ∈ PI.ZerosNear chiOne t ↔ NontrivialZetaZero ρ ∧ |ρ.im - t| ≤ 1 := by
  rw [nontrivialZetaZero_iff]
  simp only [PI.ZerosNear, mem_setOf_eq, LFunction_chiOne]
  tauto

lemma mem_zerosBelow {T : ℝ} {ρ : ℂ} :
    ρ ∈ PI.ZerosBelow chiOne T ↔ NontrivialZetaZero ρ ∧ |ρ.im| < T := by
  rw [nontrivialZetaZero_iff]
  simp only [PI.ZerosBelow, mem_setOf_eq, LFunction_chiOne]
  tauto

lemma zeroMult_eq (ρ : ℂ) :
    analyticOrderNatAt (DirichletCharacter.LFunction chiOne) ρ = zeroMult ρ := by
  rw [LFunction_chiOne]; rfl

/-- The zero count near a height, for `ζ`. -/
lemma zero_window {C : ℝ} (hW : PI.ZerosWindowWith C) (t : ℝ) :
    ∃ F : Finset ℂ, (∀ ρ, ρ ∈ F ↔ NontrivialZetaZero ρ ∧ |ρ.im - t| ≤ 1) ∧
      ∑ ρ ∈ F, (zeroMult ρ : ℝ) ≤ C * Real.log (|t| + 2) := by
  obtain ⟨hfin, hsum⟩ := hW 1 chiOne chiOne_primitive t
  refine ⟨hfin.toFinset, fun ρ => by rw [hfin.mem_toFinset, mem_zerosNear], ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hsum
  simp only [zeroMult_eq, Nat.cast_one, one_mul] at hsum
  exact hsum

lemma psi0_chiOne (x : ℝ) : PI.psi0 chiOne x = ((ψ x - x : ℝ) : ℂ) := by
  have hI : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by ext n; simp [Nat.succ_le_iff]
  have hone : ∀ n : ℕ, chiOne (n : ZMod 1) = 1 := fun n =>
    MulChar.one_apply (isUnit_of_subsingleton _)
  unfold PI.psi0
  rw [if_pos rfl, hI]
  simp only [hone, mul_one]
  rw [Chebyshev.psi]
  push_cast
  rfl

lemma log_four_ge_one : (1 : ℝ) ≤ Real.log 4 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_gt_d9
  rw [h]; linarith

/-- `UnitZeroCountInput` from the upstream zero count. -/
theorem unitZeroCountInput_of_zerosWindow (hW : PI.ZerosWindow) : UnitZeroCountInput := by
  obtain ⟨C, hC, hW⟩ := hW
  refine ⟨4 * C, by positivity, fun k hk => ?_⟩
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨F₁, hF₁, hS₁⟩ := zero_window hW ((k : ℝ) + 1)
  obtain ⟨F₂, hF₂, hS₂⟩ := zero_window hW (-((k : ℝ) + 1))
  rw [abs_of_pos (by linarith)] at hS₁
  rw [abs_neg, abs_of_pos (by linarith)] at hS₂
  have hsub : zerosUpTo ((k : ℝ) + 1) \ zerosUpTo (k : ℝ) ⊆ F₁ ∪ F₂ := by
    intro ρ hρ
    rw [Finset.mem_sdiff, mem_zerosUpTo, mem_zerosUpTo] at hρ
    have him : (k : ℝ) < |ρ.im| := by
      by_contra h
      exact hρ.2 ⟨hρ.1.1, not_lt.1 h⟩
    rw [Finset.mem_union, hF₁, hF₂]
    rcases le_or_gt 0 ρ.im with h0 | h0
    · left
      rw [abs_of_nonneg h0] at him
      have h1 := hρ.1.2
      rw [abs_of_nonneg h0] at h1
      exact ⟨hρ.1.1, by rw [abs_le]; constructor <;> linarith⟩
    · right
      rw [abs_of_neg h0] at him
      have h1 := hρ.1.2
      rw [abs_of_neg h0] at h1
      exact ⟨hρ.1.1, by rw [abs_le]; constructor <;> linarith⟩
  have hnn : ∀ ρ : ℂ, 0 ≤ (zeroMult ρ : ℝ) := fun ρ => Nat.cast_nonneg _
  have h1 : ∑ ρ ∈ zerosUpTo ((k : ℝ) + 1) \ zerosUpTo (k : ℝ), (zeroMult ρ : ℝ) ≤
      ∑ ρ ∈ F₁ ∪ F₂, (zeroMult ρ : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun ρ _ _ => hnn ρ
  have h2 : ∑ ρ ∈ F₁ ∪ F₂, (zeroMult ρ : ℝ) ≤
      ∑ ρ ∈ F₁, (zeroMult ρ : ℝ) + ∑ ρ ∈ F₂, (zeroMult ρ : ℝ) := by
    have := Finset.sum_union_inter (s₁ := F₁) (s₂ := F₂) (f := fun ρ : ℂ => (zeroMult ρ : ℝ))
    have h3 : 0 ≤ ∑ ρ ∈ F₁ ∩ F₂, (zeroMult ρ : ℝ) := Finset.sum_nonneg fun ρ _ => hnn ρ
    linarith
  have hlog : Real.log ((k : ℝ) + 1 + 2) ≤ 2 * Real.log ((k : ℝ) + 1) := by
    have h3 : Real.log (((k : ℝ) + 1) ^ 2) = 2 * Real.log ((k : ℝ) + 1) := by
      rw [Real.log_pow]; norm_num
    rw [← h3]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have h4 : C * Real.log ((k : ℝ) + 1 + 2) ≤ C * (2 * Real.log ((k : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hlog hC.le
  linarith

/-- `ExplicitFormulaInput` from the upstream explicit formula and zero count. -/
theorem explicitFormulaInput_of_upstream (hE : PI.ExplicitFormula) (hW : PI.ZerosWindow) :
    ExplicitFormulaInput := by
  obtain ⟨CE, hCE, hE⟩ := hE
  obtain ⟨CW, hCW, hW⟩ := hW
  -- the constant term of the upstream bound
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = ∑ᶠ ρ ∈ PI.ZerosBelow chiOne 1,
      (analyticOrderNatAt (DirichletCharacter.LFunction chiOne) ρ : ℝ) / ‖ρ‖ := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by
    have hfin : (PI.ZerosBelow chiOne 1).Finite :=
      (zeroBox_finite 1).subset fun ρ hρ => by
        rw [mem_zerosBelow] at hρ
        exact ⟨hρ.1, hρ.2.le⟩
    rw [hK₁, finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact Finset.sum_nonneg fun ρ _ => by positivity
  refine ⟨CE * (5 + K₁) + 2 * CW, by positivity, fun n hn => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (n : ℝ) + 1 / 2 := ⟨_, rfl⟩
  rw [← hx]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx2 : 2 ≤ x := by rw [hx]; linarith
  have hx0 : 0 < x := by linarith
  refine ⟨x, le_rfl, by linarith, ?_⟩
  -- the upstream formula with `u = T = x`
  obtain ⟨hfin, hbound⟩ := hE 1 chiOne chiOne_primitive x x hx2 le_rfl
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, psi0_chiOne, ← hK₁] at hbound
  simp only [zeroMult_eq, Nat.cast_one, one_mul] at hbound
  obtain ⟨S, hS⟩ : ∃ S : Finset ℂ, S = hfin.toFinset := ⟨_, rfl⟩
  rw [← hS] at hbound
  have hSmem : ∀ ρ, ρ ∈ S ↔ NontrivialZetaZero ρ ∧ |ρ.im| < x := fun ρ => by
    rw [hS, hfin.mem_toFinset, mem_zerosBelow]
  have hSsub : S ⊆ zerosUpTo x := fun ρ hρ => by
    rw [hSmem] at hρ
    exact mem_zerosUpTo.2 ⟨hρ.1, hρ.2.le⟩
  -- the zeros on the boundary `|Im ρ| = x`
  obtain ⟨F₁, hF₁, hS₁⟩ := zero_window hW x
  obtain ⟨F₂, hF₂, hS₂⟩ := zero_window hW (-x)
  rw [abs_of_pos hx0] at hS₁
  rw [abs_neg, abs_of_pos hx0] at hS₂
  have hnn : ∀ ρ : ℂ, 0 ≤ (zeroMult ρ : ℝ) := fun ρ => Nat.cast_nonneg _
  have hbd : ∀ ρ ∈ zerosUpTo x \ S, NontrivialZetaZero ρ ∧ |ρ.im| = x := by
    intro ρ hρ
    rw [Finset.mem_sdiff, mem_zerosUpTo, hSmem] at hρ
    refine ⟨hρ.1.1, le_antisymm hρ.1.2 ?_⟩
    by_contra h
    exact hρ.2 ⟨hρ.1.1, not_le.1 h⟩
  have hbdsub : zerosUpTo x \ S ⊆ F₁ ∪ F₂ := by
    intro ρ hρ
    obtain ⟨h1, h2⟩ := hbd ρ hρ
    rw [Finset.mem_union, hF₁, hF₂]
    rcases le_or_gt 0 ρ.im with h0 | h0
    · left
      rw [abs_of_nonneg h0] at h2
      exact ⟨h1, by rw [h2]; simp⟩
    · right
      rw [abs_of_neg h0] at h2
      exact ⟨h1, by rw [abs_le]; constructor <;> linarith⟩
  have hbdcount : ∑ ρ ∈ zerosUpTo x \ S, (zeroMult ρ : ℝ) ≤ 2 * CW * Real.log (x + 2) := by
    have h1 : ∑ ρ ∈ zerosUpTo x \ S, (zeroMult ρ : ℝ) ≤ ∑ ρ ∈ F₁ ∪ F₂, (zeroMult ρ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hbdsub fun ρ _ _ => hnn ρ
    have h2 := Finset.sum_union_inter (s₁ := F₁) (s₂ := F₂) (f := fun ρ : ℂ => (zeroMult ρ : ℝ))
    have h3 : 0 ≤ ∑ ρ ∈ F₁ ∩ F₂, (zeroMult ρ : ℝ) := Finset.sum_nonneg fun ρ _ => hnn ρ
    linarith
  have hbdnorm : ‖∑ ρ ∈ zerosUpTo x \ S, (zeroMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
      ∑ ρ ∈ zerosUpTo x \ S, (zeroMult ρ : ℝ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
    obtain ⟨h1, h2⟩ := hbd ρ hρ
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have h3 : x ^ ρ.re ≤ x := by
      calc x ^ ρ.re ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (nontrivialZero_re_lt_one h1).le
        _ = x := Real.rpow_one x
    have h4 : x ≤ ‖ρ‖ := by rw [← h2]; exact Complex.abs_im_le_norm ρ
    have h5 : 0 < ‖ρ‖ := hx0.trans_le h4
    rw [div_le_iff₀ h5]
    exact mul_le_mul_of_nonneg_left (h3.trans h4) (hnn ρ)
  -- split the sum at the boundary
  have hsplit : zeroSumTrunc x x = ∑ ρ ∈ zerosUpTo x \ S, (zeroMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ +
      ∑ ρ ∈ S, (zeroMult ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) := by
    rw [zeroSumTrunc, ← Finset.sum_sdiff hSsub]
    congr 1
    exact Finset.sum_congr rfl fun ρ _ => mul_div_assoc _ _ _
  have hlogx : Real.log (x * x) = 2 * Real.log x := by
    rw [Real.log_mul hx0.ne' hx0.ne']; ring
  have hterm : x * Real.log (x * x) ^ 2 / x = 4 * Real.log x ^ 2 := by
    rw [hlogx]; field_simp; ring
  rw [hterm] at hbound
  -- the logarithms
  have hℓ1 : 1 ≤ Real.log (2 * x) := log_four_ge_one.trans (Real.log_le_log (by norm_num) (by linarith))
  have hℓx : Real.log x ≤ Real.log (2 * x) := Real.log_le_log hx0 (by linarith)
  have hℓx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hℓ2 : Real.log (x + 2) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
  have hsq1 : Real.log (2 * x) ≤ Real.log (2 * x) ^ 2 := by nlinarith
  have hsqx : Real.log x ^ 2 ≤ Real.log (2 * x) ^ 2 := pow_le_pow_left₀ hℓx0 hℓx 2
  have hE1 : CE * (4 * Real.log x ^ 2 + Real.log x + K₁) ≤ CE * ((5 + K₁) * Real.log (2 * x) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hCE.le
    nlinarith
  have hW1 : 2 * CW * Real.log (x + 2) ≤ 2 * CW * Real.log (2 * x) ^ 2 :=
    mul_le_mul_of_nonneg_left (hℓ2.trans hsq1) (by positivity)
  have hfinal : ((ψ x - x : ℝ) : ℂ) + zeroSumTrunc x x =
      (((ψ x - x : ℝ) : ℂ) + ∑ ρ ∈ S, (zeroMult ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) +
        ∑ ρ ∈ zerosUpTo x \ S, (zeroMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
    rw [hsplit]; ring
  rw [hfinal]
  calc ‖(((ψ x - x : ℝ) : ℂ) + ∑ ρ ∈ S, (zeroMult ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) +
        ∑ ρ ∈ zerosUpTo x \ S, (zeroMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖
      ≤ ‖((ψ x - x : ℝ) : ℂ) + ∑ ρ ∈ S, (zeroMult ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ +
        ‖∑ ρ ∈ zerosUpTo x \ S, (zeroMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ := norm_add_le _ _
    _ ≤ CE * (4 * Real.log x ^ 2 + Real.log x + K₁) + 2 * CW * Real.log (x + 2) :=
        add_le_add hbound (hbdnorm.trans hbdcount)
    _ ≤ (CE * (5 + K₁) + 2 * CW) * Real.log (2 * x) ^ 2 := by nlinarith

/-- `UnitZeroCountInput`, from the upstream theorem `zerosWindow_closed`. -/
theorem unitZeroCountInput : UnitZeroCountInput :=
  unitZeroCountInput_of_zerosWindow zerosWindow_closed

/-- `ExplicitFormulaInput`, from the upstream theorems `explicitFormula_closed` and
`zerosWindow_closed`. -/
theorem explicitFormulaInput : ExplicitFormulaInput :=
  explicitFormulaInput_of_upstream explicitFormula_closed zerosWindow_closed

end JustRH
