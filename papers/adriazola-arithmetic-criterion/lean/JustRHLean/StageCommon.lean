import Mathlib
import JustRHLean.WindowFamily
import JustRHLean.Upstream.Formalism.GL3MeanSquares.HookFormulaTorsion.TwistIsPrimitiveCharacter

/-!
# Shared steps for the two stage theorems (long manuscript, Theorems 5.10 and 5.12)

* `badAll t Q P`: the members `q` of `P` for which some real primitive `θ` modulo `t` has a twist
  `tw θ q` with a zero in the box `Re s > 1 - 1/400`, `|Im s| ≤ Q`. `badAll_card` bounds its size by
  the upstream box count `BoxCountHyp` (Proposition `boxes` of the long manuscript).
* `good_of_not_bad`: outside `badAll`, every such twist is `GoodFor Q`.
* `ev_log_pow_le`: `K (log Y)^k ≤ Y^a` for large `Y`.
* elementary size lemmas for the anchor `x = Y^J`.
-/

noncomputable section

namespace JustRH

open Finset Classical Filter
open Formalism.HermitianLattices.ZeroFreeRegionGL2

/-- Members of `P` whose twist of `θ` has a zero in the box. -/
def badSet {t : ℕ} [NeZero t] (θ : DirichletCharacter ℂ t) (Q : ℝ) (P : Finset ℕ) : Finset ℕ :=
  P.filter (fun q => ∃ h : Fact q.Prime, ¬ ZeroFreeBox Q (@tw t θ q h))

lemma mem_badSet {t : ℕ} [NeZero t] (θ : DirichletCharacter ℂ t) (Q : ℝ) (P : Finset ℕ) (q : ℕ) :
    q ∈ badSet θ Q P ↔ q ∈ P ∧ ∃ h : Fact q.Prime, ¬ ZeroFreeBox Q (@tw t θ q h) := by
  rw [badSet, Finset.mem_filter]

lemma badCard {C : ℝ} (hBC : BoxCountHyp C) {t : ℕ} [NeZero t] (θ : DirichletCharacter ℂ t)
    (Q : ℝ) (P : Finset ℕ) (h1 : θ.IsPrimitive) (h2 : θ ^ 2 = 1)
    (hP : ∀ q ∈ P, q % 4 = 3 ∧ q.Coprime t ∧ ((t * q : ℕ) : ℝ) ≤ Q) :
    ((badSet θ Q P).card : ℝ) ≤ C * Q ^ (1 / 4 : ℝ) := by
  refine hBC t θ Q (badSet θ Q P) h1 h2 ?_
  intro q hq
  obtain ⟨hqP, hF, hz⟩ := (mem_badSet θ Q P q).1 hq
  obtain ⟨h4, hc, hQ⟩ := hP q hqP
  exact ⟨hF, h4, hc, hQ, hz⟩

/-- The union of `badSet θ` over the real primitive `θ` modulo `t`. -/
def badAll (t : ℕ) [NeZero t] (Q : ℝ) (P : Finset ℕ) : Finset ℕ :=
  (Finset.univ.filter fun θ : DirichletCharacter ℂ t => θ.IsPrimitive ∧ θ ^ 2 = 1).biUnion
    fun θ => badSet θ Q P

lemma boxConst_nonneg {C : ℝ} (hBC : BoxCountHyp C) (Q : ℝ) : 0 ≤ C * Q ^ (1 / 4 : ℝ) := by
  have h := hBC 1 one1 Q ∅ DirichletCharacter.isPrimitive_one_level_one (one_pow 2)
    (by intro q hq; simp at hq)
  simpa using h

lemma badAll_card {C : ℝ} (hBC : BoxCountHyp C) (t : ℕ) [NeZero t] (Q : ℝ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q % 4 = 3 ∧ q.Coprime t ∧ ((t * q : ℕ) : ℝ) ≤ Q) :
    ((badAll t Q P).card : ℝ) ≤
      (Fintype.card (DirichletCharacter ℂ t) : ℝ) * (C * Q ^ (1 / 4 : ℝ)) := by
  have h0 := boxConst_nonneg hBC Q
  unfold badAll
  set F := Finset.univ.filter fun θ : DirichletCharacter ℂ t => θ.IsPrimitive ∧ θ ^ 2 = 1
  have h1 : ((F.biUnion fun θ => badSet θ Q P).card : ℝ) ≤ ∑ θ ∈ F, ((badSet θ Q P).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have h2 : ∑ θ ∈ F, ((badSet θ Q P).card : ℝ) ≤ ∑ _θ ∈ F, C * Q ^ (1 / 4 : ℝ) :=
    Finset.sum_le_sum fun θ hθ =>
      badCard hBC θ Q P (Finset.mem_filter.mp hθ).2.1 (Finset.mem_filter.mp hθ).2.2 hP
  have h3 : ∑ _θ ∈ F, C * Q ^ (1 / 4 : ℝ) = (F.card : ℝ) * (C * Q ^ (1 / 4 : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have h4 : (F.card : ℝ) ≤ (Fintype.card (DirichletCharacter ℂ t) : ℝ) := by
    exact_mod_cast Finset.card_le_univ F
  calc ((F.biUnion fun θ => badSet θ Q P).card : ℝ) ≤ (F.card : ℝ) * (C * Q ^ (1 / 4 : ℝ)) := by
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 h0

lemma good_of_not_bad {t : ℕ} [NeZero t] (θ : DirichletCharacter ℂ t) (Q : ℝ) (P : Finset ℕ)
    (q : ℕ) [hF : Fact q.Prime] (h1 : θ.IsPrimitive) (h2 : θ ^ 2 = 1) (hq2 : q ≠ 2)
    (hc : q.Coprime t) (hQ : ((t * q : ℕ) : ℝ) ≤ Q) (hqP : q ∈ P) (hb : q ∉ badAll t Q P) :
    GoodFor Q (tw θ q) ∧ tw θ q ≠ 1 := by
  have hT : TwPrimitive := Formalism.HermitianLattices.ThinSetIntegral.twist_is_primitive_character
  unfold TwPrimitive at hT
  obtain ⟨hp, hne, hsq⟩ := hT.2 t θ q h1 hq2 hc
  refine ⟨?_, hne⟩
  unfold GoodFor
  refine ⟨hp, hsq h2, hQ, ?_⟩
  by_contra hz
  apply hb
  unfold badAll
  rw [Finset.mem_biUnion]
  exact ⟨θ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, (mem_badSet θ Q P q).2 ⟨hqP, hF, hz⟩⟩

lemma mem_PPset {m a q : ℕ} {X : ℝ} (hX : 0 ≤ X) (h : q ∈ PPset m a X) :
    q.Prime ∧ q % m = a % m ∧ X ^ (1 / 2 : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ X := by
  rw [PPset, Finset.mem_filter, Finset.mem_Icc] at h
  obtain ⟨⟨_, hq⟩, hp, hm, hlt⟩ := h
  exact ⟨hp, hm, hlt, (Nat.le_floor_iff hX).1 hq⟩

/-- `K (log Y)^k ≤ Y^a` for large `Y`. -/
lemma ev_log_pow_le (K a : ℝ) (ha : 0 < a) (k : ℕ) :
    ∀ᶠ Y : ℝ in atTop, K * Real.log Y ^ k ≤ Y ^ a := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) ha).def
    (c := 1 / (|K| + 1)) (by positivity)
  filter_upwards [h, eventually_ge_atTop 1] with Y hY hY1
  have hl : 0 ≤ Real.log Y := Real.log_nonneg hY1
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl k),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) a)] at hY
  have h1 : K * Real.log Y ^ k ≤ (|K| + 1) * Real.log Y ^ k :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (pow_nonneg hl k)
  have h2 : (|K| + 1) * Real.log Y ^ k ≤ (|K| + 1) * (1 / (|K| + 1) * Y ^ a) :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  have h3 : (|K| + 1) * (1 / (|K| + 1) * Y ^ a) = Y ^ a := by field_simp
  linarith

lemma ev_rpow_ge (K a : ℝ) (ha : 0 < a) : ∀ᶠ Y : ℝ in atTop, K ≤ Y ^ a :=
  (tendsto_rpow_atTop ha).eventually_ge_atTop K

/-- `(Y^J)^(ε/J/c) = Y^(ε/c)`. -/
lemma rpow_anchor_div {Y J : ℝ} (hY : 0 ≤ Y) (hJ : J ≠ 0) (ε c : ℝ) :
    (Y ^ J) ^ (ε / J / c) = Y ^ (ε / c) := by
  rw [← Real.rpow_mul hY]
  congr 1
  field_simp

/-- `(Y^J)^(ε/J) = Y^ε`. -/
lemma rpow_anchor {Y J : ℝ} (hY : 0 ≤ Y) (hJ : J ≠ 0) (ε : ℝ) : (Y ^ J) ^ (ε / J) = Y ^ ε := by
  rw [← Real.rpow_mul hY]
  congr 1
  field_simp

/-- Markov bookkeeping: `4V ≤ T` gives `V c / T ≤ c / 4`. -/
lemma quarter_of_le {V T c : ℝ} (hT : 0 < T) (hc : 0 ≤ c) (h : 4 * V ≤ T) : V * c / T ≤ c / 4 := by
  rw [div_le_div_iff₀ hT (by norm_num)]
  nlinarith

lemma log_eight_le : Real.log 8 ≤ 7 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)
  linarith

/-- Markov bookkeeping: `8V ≤ T` gives `V c / T ≤ c / 8`. -/
lemma eighth_of_le {V T c : ℝ} (hT : 0 < T) (hc : 0 ≤ c) (h : 8 * V ≤ T) : V * c / T ≤ c / 8 := by
  rw [div_le_div_iff₀ hT (by norm_num)]
  nlinarith

/-- The number of Dirichlet characters modulo `n` is at most `n`. -/
lemma card_dc_le (n : ℕ) [NeZero n] : (Fintype.card (DirichletCharacter ℂ n) : ℝ) ≤ n := by
  have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ n
  rw [Nat.card_eq_fintype_card] at h
  rw [h]
  exact_mod_cast Nat.totient_le n

lemma mem_PPset_mod {q d : ℕ} (hq : 0 < q) (hq2 : q % 2 = 1)
    (h : d % (16 * q) = (8 * q - 1) % (16 * q)) : d % 16 = 7 ∧ q ∣ d + 1 := by
  have h1 : (8 * q - 1) % (16 * q) = 8 * q - 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1] at h
  constructor
  · have h2 : d % 16 = (d % (16 * q)) % 16 := (Nat.mod_mod_of_dvd d (Dvd.intro q rfl)).symm
    rw [h2, h]; omega
  · have h2 := Nat.div_add_mod d (16 * q)
    rw [h] at h2
    refine ⟨16 * (d / (16 * q)) + 8, ?_⟩
    have : d + 1 = 16 * q * (d / (16 * q)) + 8 * q := by omega
    rw [this]; ring

end JustRH
