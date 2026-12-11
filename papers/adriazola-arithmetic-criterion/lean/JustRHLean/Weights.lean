import JustRHLean.AuxiliaryField

/-!
# JustRH, Section 5: choosing the weights for one shift

Lemma `weight_count` proves the size and translate bounds of Lemma 5.1 of Paper 1
for a finite commutative group. The proof uses `exists_concentrated` for the
Chernoff estimate and `weight_count_of_concentrated` to deduce the two bounds.

* `field_projection` is equation `eq:field-projection` of §4. It is proved by the
  four-character calculation: orthogonality on `H`, then the four characters
  `χ_{-d}^a χ_{-q}^b`, whose primitive characters are identified with `chiNeg` and `chiNegProd`.
* `prop:one-shift` is `JustRH.one_shift` in `OneShift.lean`. This file has its definitions
  (`excess`, `WeightRanges`, `WeightCount`, `Qnorm`, `FieldWindowAt`).

Conventions, as in `AuxiliaryField`. The group `𝒢` is multiplicative, the coordinate `(i, j, h)`
of the manuscript is `(ofAdd i, ofAdd j, h)`, and `H` is `AuxH e` with `n = 2 ^ e`.
-/

noncomputable section

namespace JustRH

/-! ## The characters of `ℤ/2ℤ` -/

lemma two_cases (i : Multiplicative (ZMod 2)) : i = 1 ∨ i = Multiplicative.ofAdd 1 := by
  revert i; decide

lemma ofAdd_one_mul_self :
    (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide

lemma ofAdd_one_ne_one : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide

/-- The nontrivial character of `ℤ/2ℤ`. -/
def sgnHom : Multiplicative (ZMod 2) →* ℂˣ where
  toFun i := if i = 1 then 1 else -1
  map_one' := by simp
  map_mul' i j := by
    rcases two_cases i with rfl | rfl <;> rcases two_cases j with rfl | rfl <;>
      simp [ofAdd_one_mul_self]

lemma sgnHom_gen : sgnHom (Multiplicative.ofAdd 1) = -1 := by
  simp [sgnHom]

lemma sgnHom_coe (i : Multiplicative (ZMod 2)) : ((sgnHom i : ℂˣ) : ℂ) = coordSign i := by
  rcases two_cases i with rfl | rfl
  · simp [coordSign]
  · rw [sgnHom_gen]; simp [coordSign, ZMod.val_one]


attribute [local instance] Classical.propDecidable

/-! ## Counts on translates -/

section Translates

variable {H : Type*} [Fintype H] [DecidableEq H] [CommGroup H]

/-- `C_s = |T ∩ (T₂ + s)|`, the number of `t ∈ T` in the translate of `T₂` by `s`. -/
def transCount (T₂ T : Finset H) (s : H) : ℕ := (T.filter fun t => t * s⁻¹ ∈ T₂).card

/-- Each `t ∈ T` occurs in `N₂` translates: `∑_s C_s = N_T N₂`. -/
lemma sum_transCount (T₂ T : Finset H) : ∑ s : H, transCount T₂ T s = T.card * T₂.card := by
  simp only [transCount, Finset.card_filter]
  rw [Finset.sum_comm]
  have h : ∀ t : H, (∑ s : H, if t * s⁻¹ ∈ T₂ then 1 else 0) = T₂.card := by
    intro t
    rw [← Finset.card_filter]
    refine Finset.card_bij' (fun s _ => t * s⁻¹) (fun u _ => u⁻¹ * t) ?_ ?_ ?_ ?_
    · intro s hs; simpa using hs
    · intro u hu; simpa using hu
    · intro s _; simp
    · intro u _; simp
  simp [h]

/-! ### The Bernoulli weights on subsets

A subset `T` has weight `p^{|T|} (1-p)^{n-|T|}`. The three lemmas below are the total mass, the
bound on the exponential moment of `|T ∩ A|`, and the resulting tail bound. -/

lemma bern_total {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    ∑ T ∈ (Finset.univ : Finset ι).powerset,
      ((∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p)) = 1 := by
  rw [← Finset.prod_add (fun _ => p) (fun _ => 1 - p) (Finset.univ : Finset ι)]
  simp

lemma bern_mgf_le {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → Prop) [DecidablePred q]
    (p τ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hτ : |τ| ≤ 1) :
    ∑ T ∈ (Finset.univ : Finset ι).powerset,
      ((∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p)) *
        Real.exp (τ * (T.filter q).card) ≤
      Real.exp (p * (Finset.univ.filter q).card * (τ + τ ^ 2)) := by
  have key := Finset.prod_add (fun i => p * (if q i then Real.exp τ else 1)) (fun _ => 1 - p)
    (Finset.univ : Finset ι)
  have hsum : ∑ T ∈ (Finset.univ : Finset ι).powerset,
      ((∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p)) * Real.exp (τ * (T.filter q).card) =
      ∏ i : ι, (p * (if q i then Real.exp τ else 1) + (1 - p)) := by
    rw [key]
    refine Finset.sum_congr rfl fun T _ => ?_
    have e : ∏ i ∈ T, (if q i then Real.exp τ else 1) = Real.exp (τ * (T.filter q).card) := by
      rw [← Finset.prod_filter, Finset.prod_const, ← Real.exp_natCast_mul, mul_comm]
    rw [Finset.prod_mul_distrib, e]
    ring
  rw [hsum]
  have h1 : Real.exp τ - 1 - τ ≤ τ ^ 2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hτ)).2
  calc ∏ i : ι, (p * (if q i then Real.exp τ else 1) + (1 - p))
      ≤ ∏ i : ι, (if q i then Real.exp (p * (τ + τ ^ 2)) else 1) := by
        apply Finset.prod_le_prod₀
        · intro i _
          split_ifs
          · nlinarith [Real.exp_pos τ]
          · linarith
        · intro i _
          split_ifs
          · have h2 : p * Real.exp τ + (1 - p) ≤ p * (τ + τ ^ 2) + 1 := by nlinarith
            exact h2.trans (Real.add_one_le_exp _)
          · linarith
    _ = Real.exp (p * (Finset.univ.filter q).card * (τ + τ ^ 2)) := by
        rw [← Finset.prod_filter, Finset.prod_const, ← Real.exp_natCast_mul]
        congr 1; ring

lemma bern_tail_le {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → Prop) [DecidablePred q]
    (p τ c : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hτ : |τ| ≤ 1) (E : Finset (Finset ι))
    (hE : ∀ T ∈ E, τ * c ≤ τ * (T.filter q).card) :
    ∑ T ∈ E, ((∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p)) ≤
      Real.exp (-(τ * c)) * Real.exp (p * (Finset.univ.filter q).card * (τ + τ ^ 2)) := by
  have hP : ∀ T : Finset ι, 0 ≤ (∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p) := fun T =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => hp0) (Finset.prod_nonneg fun _ _ => by linarith)
  calc ∑ T ∈ E, ((∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p))
      ≤ ∑ T ∈ E, Real.exp (-(τ * c)) * (((∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p)) *
          Real.exp (τ * (T.filter q).card)) := by
        refine Finset.sum_le_sum fun T hT => ?_
        have h1 : 1 ≤ Real.exp (-(τ * c)) * Real.exp (τ * (T.filter q).card) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hE T hT])
        calc (∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p)
            = ((∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p)) * 1 := (mul_one _).symm
          _ ≤ ((∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p)) *
              (Real.exp (-(τ * c)) * Real.exp (τ * (T.filter q).card)) :=
            mul_le_mul_of_nonneg_left h1 (hP T)
          _ = _ := by ring
    _ ≤ ∑ T ∈ (Finset.univ : Finset ι).powerset, Real.exp (-(τ * c)) *
          (((∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p)) *
            Real.exp (τ * (T.filter q).card)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun T _ => by simp)
          (fun T _ _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg (hP T) (Real.exp_pos _).le))
    _ = Real.exp (-(τ * c)) * ∑ T ∈ (Finset.univ : Finset ι).powerset,
          (((∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p)) *
            Real.exp (τ * (T.filter q).card)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (bern_mgf_le q p τ hp0 hp1 hτ) (Real.exp_pos _).le

/-- The Chernoff step in the proof of `lem:weight-count`. With `μ = p N₂` and
`12 log n ≤ κ² μ`, some `T ⊆ H` has `|C_s - μ| ≤ κ μ` for every `s`. -/
theorem exists_concentrated (T₂ : Finset H) (p κ : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 2) (hn : 2 ≤ Fintype.card H)
    (hκμ : 12 * Real.log (Fintype.card H) ≤ κ ^ 2 * (p * T₂.card)) :
    ∃ T : Finset H, ∀ s : H,
      |(transCount T₂ T s : ℝ) - p * T₂.card| ≤ κ * (p * T₂.card) := by
  by_contra hcon
  push Not at hcon
  set μ : ℝ := p * (T₂.card : ℝ) with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hP0 : ∀ T : Finset H, 0 ≤ (∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p) := fun T =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => hp.le) (Finset.prod_nonneg fun _ _ => by linarith)
  have hcardA : ∀ s : H, (Finset.univ.filter fun u : H => u * s⁻¹ ∈ T₂).card = T₂.card := by
    intro s
    refine Finset.card_bij' (fun u _ => u * s⁻¹) (fun v _ => v * s) ?_ ?_ ?_ ?_
    · intro u hu; simpa using hu
    · intro v hv; simpa using hv
    · intro u _; simp
    · intro v _; simp
  have hτ1 : |κ / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hτ2 : |-(κ / 2)| ≤ 1 := by rw [abs_neg]; exact hτ1
  -- the two tails at each shift
  have hup : ∀ s : H, ∑ T ∈ (Finset.univ : Finset H).powerset.filter
      (fun T => (1 + κ) * μ < (transCount T₂ T s : ℝ)),
      ((∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p)) ≤ Real.exp (-(κ ^ 2 * μ / 4)) := by
    intro s
    have h := bern_tail_le (fun u : H => u * s⁻¹ ∈ T₂) p (κ / 2) ((1 + κ) * μ) hp.le hp1 hτ1
      ((Finset.univ : Finset H).powerset.filter
        (fun T => (1 + κ) * μ < (transCount T₂ T s : ℝ))) (fun T hT => by
        have h1 := (Finset.mem_filter.1 hT).2
        unfold transCount at h1
        nlinarith)
    rw [hcardA s, ← Real.exp_add] at h
    refine h.trans (Real.exp_le_exp.2 (le_of_eq ?_))
    rw [hμ]; ring
  have hlo : ∀ s : H, ∑ T ∈ (Finset.univ : Finset H).powerset.filter
      (fun T => (transCount T₂ T s : ℝ) < (1 - κ) * μ),
      ((∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p)) ≤ Real.exp (-(κ ^ 2 * μ / 4)) := by
    intro s
    have h := bern_tail_le (fun u : H => u * s⁻¹ ∈ T₂) p (-(κ / 2)) ((1 - κ) * μ) hp.le hp1 hτ2
      ((Finset.univ : Finset H).powerset.filter
        (fun T => (transCount T₂ T s : ℝ) < (1 - κ) * μ)) (fun T hT => by
        have h1 := (Finset.mem_filter.1 hT).2
        unfold transCount at h1
        nlinarith)
    rw [hcardA s, ← Real.exp_add] at h
    refine h.trans (Real.exp_le_exp.2 (le_of_eq ?_))
    rw [hμ]; ring
  -- every subset is in one of the tails
  have hcover : ∑ T ∈ (Finset.univ : Finset H).powerset,
      ((∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p)) ≤
      ∑ s : H, (∑ T ∈ (Finset.univ : Finset H).powerset.filter
          (fun T => (1 + κ) * μ < (transCount T₂ T s : ℝ)),
          ((∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p)) +
        ∑ T ∈ (Finset.univ : Finset H).powerset.filter
          (fun T => (transCount T₂ T s : ℝ) < (1 - κ) * μ),
          ((∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p))) := by
    simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun T _ => ?_
    obtain ⟨s, hs⟩ := hcon T
    refine le_trans ?_ (Finset.single_le_sum (f := fun s : H =>
      (if (1 + κ) * μ < (transCount T₂ T s : ℝ) then
          (∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p) else 0) +
        (if (transCount T₂ T s : ℝ) < (1 - κ) * μ then
          (∏ _i ∈ T, p) * ∏ _i ∈ Finset.univ \ T, (1 - p) else 0))
      (fun s _ => by have := hP0 T; split_ifs <;> linarith) (Finset.mem_univ s))
    have := hP0 T
    rcases lt_abs.1 hs with h1 | h1
    · have hpos : (1 + κ) * μ < (transCount T₂ T s : ℝ) := by linarith
      simp only [hpos, ↓reduceIte]; split_ifs <;> linarith
    · have hneg : (transCount T₂ T s : ℝ) < (1 - κ) * μ := by linarith
      simp only [hneg, ↓reduceIte]; split_ifs <;> linarith
  rw [bern_total] at hcover
  have hsum := hcover.trans (Finset.sum_le_sum fun s _ => add_le_add (hup s) (hlo s))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  -- `2 n exp(-κ² μ / 4) ≤ 2 / n² < 1`
  set n : ℝ := (Fintype.card H : ℝ) with hn'
  have hn2 : (2 : ℝ) ≤ n := by rw [hn']; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have hL : Real.exp (Real.log n) = n := Real.exp_log hn0
  have hexp : Real.exp (-(κ ^ 2 * μ / 4)) ≤ 1 / n ^ 3 := by
    have h3 : Real.exp (-(3 * Real.log n)) = 1 / n ^ 3 := by
      rw [Real.exp_neg, show 3 * Real.log n = Real.log n + Real.log n + Real.log n by ring,
        Real.exp_add, Real.exp_add, hL]
      field_simp
    rw [← h3]
    exact Real.exp_le_exp.2 (by linarith)
  have h4 : n * (1 / n ^ 3 + 1 / n ^ 3) = 2 / n ^ 2 := by field_simp; ring
  have h5 : 2 / n ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have : n * (Real.exp (-(κ ^ 2 * μ / 4)) + Real.exp (-(κ ^ 2 * μ / 4))) ≤
      n * (1 / n ^ 3 + 1 / n ^ 3) := mul_le_mul_of_nonneg_left (add_le_add hexp hexp) hn0.le
  linarith

/-- The deterministic half of `lem:weight-count`: concentration of every `C_s` around
`μ = p N₂` gives the size bound and `eq:weight-count`. -/
theorem weight_count_of_concentrated (T₂ T : Finset H) (hT₂ : T₂.Nonempty) (p κ : ℝ)
    (hp : 0 < p) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2)
    (h : ∀ s : H, |(transCount T₂ T s : ℝ) - p * T₂.card| ≤ κ * (p * T₂.card)) :
    p * Fintype.card H / 2 ≤ T.card ∧ (T.card : ℝ) ≤ 2 * p * Fintype.card H ∧
    ∀ s : H, |(transCount T₂ T s : ℝ) /
      (T.card * ((T₂.card : ℝ) / Fintype.card H)) - 1| ≤ 4 * κ := by
  set n : ℝ := (Fintype.card H : ℝ) with hn
  set N₂ : ℝ := (T₂.card : ℝ) with hN₂
  set μ : ℝ := p * N₂ with hμ
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hN0 : 0 < N₂ := by rw [hN₂]; exact_mod_cast hT₂.card_pos
  have hμ0 : 0 < μ := mul_pos hp hN0
  have hsum : ∑ s : H, (transCount T₂ T s : ℝ) = T.card * N₂ := by
    rw [hN₂]; exact_mod_cast sum_transCount T₂ T
  have hlo : n * ((1 - κ) * μ) ≤ T.card * N₂ := by
    rw [← hsum, hn, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun s _ => by have := abs_le.1 (h s); linarith
  have hhi : (T.card : ℝ) * N₂ ≤ n * ((1 + κ) * μ) := by
    rw [← hsum, hn, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun s _ => by have := abs_le.1 (h s); linarith
  have hTlo : (1 - κ) * (p * n) ≤ T.card := by
    have : (1 - κ) * (p * n) * N₂ ≤ T.card * N₂ := by rw [hμ] at hlo; linarith
    exact le_of_mul_le_mul_right this hN0
  have hThi : (T.card : ℝ) ≤ (1 + κ) * (p * n) := by
    have : (T.card : ℝ) * N₂ ≤ (1 + κ) * (p * n) * N₂ := by rw [hμ] at hhi; linarith
    exact le_of_mul_le_mul_right this hN0
  have hpn : 0 < p * n := mul_pos hp hn0
  refine ⟨by nlinarith, by nlinarith, fun s => ?_⟩
  set A : ℝ := (T.card : ℝ) * (N₂ / n) with hA
  have hAlo : (1 - κ) * μ ≤ A := by
    rw [hA, hμ, ← mul_div_assoc, le_div_iff₀ hn0]; nlinarith
  have hAhi : A ≤ (1 + κ) * μ := by
    rw [hA, hμ, ← mul_div_assoc, div_le_iff₀ hn0]; nlinarith
  have hA0 : 0 < A := lt_of_lt_of_le (by nlinarith) hAlo
  have hs := abs_le.1 (h s)
  rw [show (transCount T₂ T s : ℝ) / A - 1 = ((transCount T₂ T s : ℝ) - A) / A by
    field_simp, abs_div, abs_of_pos hA0, div_le_iff₀ hA0, abs_le]
  constructor <;> nlinarith

/-- `lem:weight-count`, first sentence, for a finite commutative group `H` of order `n ≥ 2`.
The condition "for sufficiently large `x`" enters as `κ ≤ 1/2`, where
`κ = (12 log n / (p N₂))^{1/2}`. -/
theorem weight_count (T₂ : Finset H) (hT₂ : T₂.Nonempty) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hn : 2 ≤ Fintype.card H)
    (hκ : Real.sqrt (12 * Real.log (Fintype.card H) / (p * T₂.card)) ≤ 1 / 2) :
    ∃ T : Finset H, p * Fintype.card H / 2 ≤ T.card ∧ (T.card : ℝ) ≤ 2 * p * Fintype.card H ∧
      ∀ s : H, |(transCount T₂ T s : ℝ) / (T.card * ((T₂.card : ℝ) / Fintype.card H)) - 1| ≤
        4 * Real.sqrt (12 * Real.log (Fintype.card H) / (p * T₂.card)) := by
  set κ := Real.sqrt (12 * Real.log (Fintype.card H) / (p * T₂.card)) with hκdef
  have hμ0 : 0 < p * (T₂.card : ℝ) := mul_pos hp (by exact_mod_cast hT₂.card_pos)
  have hlog : 0 < Real.log (Fintype.card H) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card H))
  have hκ0 : 0 < κ := Real.sqrt_pos.2 (by positivity)
  have hκμ : 12 * Real.log (Fintype.card H) ≤ κ ^ 2 * (p * T₂.card) := by
    rw [hκdef, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hμ0.ne']
  obtain ⟨T, hT⟩ := exists_concentrated T₂ p κ hp hp1 hκ0 hκ hn hκμ
  exact ⟨T, weight_count_of_concentrated T₂ T hT₂ p κ hp hκ0.le hκ hT⟩

end Translates

section InducedCharacters

open DirichletCharacter

/-! ## `G_η` across equal levels, and `Gprim` of induced characters -/

lemma Geta_congr {N M : ℕ} (iN : NeZero N) (iM : NeZero M) (h : N = M)
    (η : DirichletCharacter ℂ N) (η' : DirichletCharacter ℂ M)
    (he : changeLevel (dvd_of_eq h) η = η') (y : ℝ) :
    @Geta N iN η y = @Geta M iM η' y := by
  subst h
  obtain rfl : iN = iM := Subsingleton.elim _ _
  rw [changeLevel_self] at he
  rw [he]

/-- `Gprim` does not change when a character is lifted to a multiple of its level. -/
lemma Gprim_changeLevel {n m : ℕ} [NeZero n] [NeZero m] (hm : n ∣ m)
    (χ : DirichletCharacter ℂ n) (y : ℝ) : Gprim (changeLevel hm χ) y = Gprim χ y := by
  have hc := conductor_changeLevel χ hm
  have key : changeLevel (dvd_of_eq hc) (changeLevel hm χ).primitiveCharacter =
      χ.primitiveCharacter := by
    apply changeLevel_injective (χ.conductor_dvd_level.trans hm)
    rw [← changeLevel_trans, changeLevel_primitiveCharacter,
      χ.primitiveCharacter.changeLevel_trans χ.conductor_dvd_level, changeLevel_primitiveCharacter]
  unfold Gprim
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hc.symm.trans h1) h2
  · exact absurd (hc.trans h2) h1
  · exact Geta_congr _ _ hc _ _ key y

/-- For a primitive character of level `N ≠ 1`, `Gprim` is `G_χ`. -/
lemma Gprim_of_isPrimitive {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hp : χ.IsPrimitive)
    (hN : N ≠ 1) (y : ℝ) : Gprim χ y = Geta χ y := by
  have hc : χ.conductor = N := hp
  unfold Gprim
  split_ifs with h1
  · exact absurd (hc.symm.trans h1) hN
  · exact Geta_congr _ _ hc _ _ (changeLevel_primitiveCharacter χ) y

lemma Gprim_one {N : ℕ} [NeZero N] (y : ℝ) : Gprim (1 : DirichletCharacter ℂ N) y = (G y : ℂ) := by
  unfold Gprim
  split_ifs with h
  · rfl
  · exact absurd conductor_one h

/-! ## The characters `χ_{-ℓ}` and `χ_{-q} χ_{-d}` are primitive -/

lemma chiNeg_isPrimitive (ℓ : ℕ) [hℓp : Fact ℓ.Prime] (hℓ : ℓ ≠ 2) : (chiNeg ℓ).IsPrimitive := by
  rcases (Nat.dvd_prime hℓp.out).1 (chiNeg ℓ).conductor_dvd_level with h | h
  · exact absurd (eq_one_iff_conductor_eq_one.2 h) (chiNeg_ne_one ℓ hℓ)
  · exact h

lemma chiNegProd_isPrimitive (q d : ℕ) [hq : Fact q.Prime] [hd : Fact d.Prime] (hqd : q ≠ d)
    (hq2 : q ≠ 2) (hd2 : d ≠ 2) : (chiNegProd q d).IsPrimitive := by
  set χ := chiNegProd q d with hχ
  have hA : (changeLevel (dvd_mul_right q d) (chiNeg q)).conductor = q := by
    rw [conductor_changeLevel]; exact chiNeg_isPrimitive q hq2
  have hB : (changeLevel (dvd_mul_left d q) (chiNeg d)).conductor = d := by
    rw [conductor_changeLevel]; exact chiNeg_isPrimitive d hd2
  have hprod : χ = changeLevel (dvd_mul_right q d) (chiNeg q) *
      changeLevel (dvd_mul_left d q) (chiNeg d) := rfl
  -- a divisor of the conductor: if `χ` factors through `m`, so does the other factor
  have hq_dvd : q ∣ χ.conductor := by
    by_contra hnot
    have hcop : Nat.Coprime χ.conductor q :=
      (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq.out).2 hnot))
    have hcd : χ.conductor ∣ d := hcop.dvd_of_dvd_mul_left χ.conductor_dvd_level
    have h1 : χ.conductor.lcm d ∣ d := Nat.lcm_dvd hcd dvd_rfl
    have h2 := conductor_mul_dvd_lcm_conductor χ (changeLevel (dvd_mul_left d q) (chiNeg d))⁻¹
    rw [conductor_inv, hB] at h2
    have h3 : χ * (changeLevel (dvd_mul_left d q) (chiNeg d))⁻¹ =
        changeLevel (dvd_mul_right q d) (chiNeg q) := by rw [hprod]; group
    rw [h3, hA] at h2
    have := (Nat.prime_dvd_prime_iff_eq hq.out hd.out).1 (h2.trans h1)
    exact hqd this
  have hd_dvd : d ∣ χ.conductor := by
    by_contra hnot
    have hcop : Nat.Coprime χ.conductor d :=
      (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hd.out).2 hnot))
    have hcd : χ.conductor ∣ q := hcop.dvd_of_dvd_mul_right χ.conductor_dvd_level
    have h1 : χ.conductor.lcm q ∣ q := Nat.lcm_dvd hcd dvd_rfl
    have h2 := conductor_mul_dvd_lcm_conductor χ (changeLevel (dvd_mul_right q d) (chiNeg q))⁻¹
    rw [conductor_inv, hA] at h2
    have h3 : χ * (changeLevel (dvd_mul_right q d) (chiNeg q))⁻¹ =
        changeLevel (dvd_mul_left d q) (chiNeg d) := by
      rw [hprod, mul_right_comm, mul_inv_cancel, one_mul]
    rw [h3, hB] at h2
    have := (Nat.prime_dvd_prime_iff_eq hd.out hq.out).1 (h2.trans h1)
    exact hqd this.symm
  have hcop : Nat.Coprime q d := (Nat.coprime_primes hq.out hd.out).2 hqd
  exact Nat.dvd_antisymm χ.conductor_dvd_level (hcop.mul_dvd_of_dvd_of_dvd hq_dvd hd_dvd)

/-! ## The four characters of `𝒢` that are trivial on `H` -/

section Four

variable (q d e : ℕ) [Fact q.Prime] [Fact d.Prime]

/-- The character `(i, j, h) ↦ α(i) β(j)` of `𝒢`. -/
def signChar (e : ℕ) (α β : Multiplicative (ZMod 2) →* ℂˣ) : AuxGal e →* ℂˣ :=
  (α.comp (MonoidHom.fst _ _)) * (β.comp ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)))

lemma signChar_apply (α β : Multiplicative (ZMod 2) →* ℂˣ) (g : AuxGal e) :
    signChar e α β g = α g.1 * β g.2.1 := rfl

/-- `1` or the sign character of `ℤ/2ℤ`. -/
def bsgn (a : Bool) : Multiplicative (ZMod 2) →* ℂˣ := if a then sgnHom else 1

/-- The four characters `χ_{-d}^a χ_{-q}^b`, as characters of `𝒢`. -/
def fourChar (e : ℕ) (x : Bool × Bool) : AuxGal e →* ℂˣ := signChar e (bsgn x.1) (bsgn x.2)

/-- The inclusion `h ↦ (0, 0, h)` of `H` in `𝒢`. -/
def inclH (e : ℕ) : AuxH e →* AuxGal e := (MonoidHom.inr _ _).comp (MonoidHom.inr _ _)

lemma inclH_apply (h : AuxH e) : inclH e h = (1, 1, h) := rfl

lemma neg_one_ne_one_units : (-1 : ℂˣ) ≠ 1 := by
  intro h
  have := congrArg Units.val h
  norm_num at this

lemma bsgn_gen (a : Bool) : bsgn a (Multiplicative.ofAdd 1) = if a then -1 else 1 := by
  cases a <;> simp [bsgn, sgnHom_gen]

lemma hom_zmod2 (α : Multiplicative (ZMod 2) →* ℂˣ) : ∃ a : Bool, α = bsgn a := by
  have hsq : α (Multiplicative.ofAdd 1) * α (Multiplicative.ofAdd 1) = 1 := by
    rw [← map_mul, ofAdd_one_mul_self, map_one]
  have hsq' : ((α (Multiplicative.ofAdd 1) : ℂˣ) : ℂ) * (α (Multiplicative.ofAdd 1) : ℂˣ) = 1 := by
    rw [← Units.val_mul, hsq, Units.val_one]
  rcases mul_self_eq_one_iff.1 hsq' with h | h
  · refine ⟨false, MonoidHom.ext fun i => ?_⟩
    rcases two_cases i with rfl | rfl
    · simp
    · exact Units.ext (by simpa [bsgn] using h)
  · refine ⟨true, MonoidHom.ext fun i => ?_⟩
    rcases two_cases i with rfl | rfl
    · simp
    · exact Units.ext (by simpa [bsgn, sgnHom_gen] using h)

lemma fourChar_comp_inclH (x : Bool × Bool) : (fourChar e x).comp (inclH e) = 1 := by
  ext h
  simp [fourChar, signChar_apply, inclH_apply]

lemma exists_fourChar {ψ : AuxGal e →* ℂˣ} (hψ : ψ.comp (inclH e) = 1) :
    ∃ x : Bool × Bool, fourChar e x = ψ := by
  obtain ⟨a, ha⟩ := hom_zmod2 (ψ.comp (MonoidHom.inl _ _))
  obtain ⟨b, hb⟩ := hom_zmod2 (ψ.comp ((MonoidHom.inr _ _).comp (MonoidHom.inl _ _)))
  refine ⟨(a, b), ?_⟩
  refine MonoidHom.ext fun g => ?_
  obtain ⟨i, j, h⟩ := g
  have hdec : ((i, j, h) : AuxGal e) =
      MonoidHom.inl _ _ i * ((MonoidHom.inr _ _).comp (MonoidHom.inl _ _) j * inclH e h) := by
    simp [inclH]
  have h1 : ψ (MonoidHom.inl _ _ i) = bsgn a i := DFunLike.congr_fun ha i
  have h2 : ψ ((MonoidHom.inr _ _).comp (MonoidHom.inl _ _) j) = bsgn b j :=
    DFunLike.congr_fun hb j
  have h3 : ψ (inclH e h) = 1 := DFunLike.congr_fun hψ h
  change bsgn a i * bsgn b j = ψ (i, j, h)
  rw [hdec, map_mul, map_mul, h1, h2, h3, mul_one]

lemma fourChar_injective : Function.Injective (fourChar e) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h1 := DFunLike.congr_fun h ((Multiplicative.ofAdd 1, 1, 1) : AuxGal e)
  have h2 := DFunLike.congr_fun h ((1, Multiplicative.ofAdd 1, 1) : AuxGal e)
  simp only [fourChar, signChar_apply, map_one, mul_one, one_mul, bsgn_gen] at h1 h2
  have hne := neg_one_ne_one_units
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all

lemma fourChar_g0 (a b : Bool) :
    (((fourChar e (a, b)) (Multiplicative.ofAdd 1, 1, 1) : ℂˣ) : ℂ) = if a then -1 else 1 := by
  simp only [fourChar, signChar_apply, map_one, mul_one, bsgn_gen]
  cases a <;> simp

/-! ### Their Dirichlet characters -/

lemma chiPsi_signChar_apply (α β : Multiplicative (ZMod 2) →* ℂˣ)
    (a : (ZMod (auxLevel q d e))ˣ) :
    chiPsi q d e (signChar e α β) a =
      ((α (legendreCoord d _ (dvd_mul_left d _) a) : ℂˣ) : ℂ) *
        ((β (legendreCoord q _ (Dvd.dvd.mul_right (dvd_mul_left q _) d) a) : ℂˣ) : ℂ) := by
  simp [chiPsi, signChar_apply, coordHom]

lemma chiPsi_one : chiPsi q d e 1 = 1 := by
  refine MulChar.ext fun a => ?_
  simp [chiPsi]

lemma sgn_legendre (ℓ N : ℕ) [Fact ℓ.Prime] [NeZero N] (h : ℓ ∣ N) (a : (ZMod N)ˣ) :
    ((sgnHom (legendreCoord ℓ N h a) : ℂˣ) : ℂ) = changeLevel h (chiNeg ℓ) a := by
  rw [sgnHom_coe, coordSign_legendreCoord, changeLevel_eq_cast_of_dvd, ZMod.unitsMap_val]

lemma chiPsi_d : chiPsi q d e (fourChar e (true, false)) =
    changeLevel (dvd_mul_left d _) (chiNeg d) := by
  refine MulChar.ext fun a => ?_
  rw [fourChar, chiPsi_signChar_apply]
  simp [bsgn, sgn_legendre]

lemma chiPsi_q : chiPsi q d e (fourChar e (false, true)) =
    changeLevel (Dvd.dvd.mul_right (dvd_mul_left q _) d) (chiNeg q) := by
  refine MulChar.ext fun a => ?_
  rw [fourChar, chiPsi_signChar_apply]
  simp [bsgn, sgn_legendre]

lemma chiPsi_qd : chiPsi q d e (fourChar e (true, true)) =
    changeLevel (n := q * d) (m := auxLevel q d e) ⟨levelM e, by simp [auxLevel]; ring⟩
      (chiNegProd q d) := by
  have hsplit : changeLevel (n := q * d) (m := auxLevel q d e) ⟨levelM e, by simp [auxLevel]; ring⟩
      (chiNegProd q d) =
      changeLevel (Dvd.dvd.mul_right (dvd_mul_left q _) d) (chiNeg q) *
        changeLevel (dvd_mul_left d _) (chiNeg d) := by
    unfold chiNegProd
    rw [map_mul, ← changeLevel_trans, ← changeLevel_trans]
  rw [hsplit]
  refine MulChar.ext fun a => ?_
  rw [fourChar, chiPsi_signChar_apply, MulChar.mul_apply]
  simp [bsgn, sgn_legendre, mul_comm]

end Four

end InducedCharacters

/-! ## The field data of §4 used in §5 -/

section FieldData

variable (q d e : ℕ) [Fact q.Prime] [Fact d.Prime]

/-- The CM type `Φ = {(0, j, h)}`: the embeddings that fix `√-d`. -/
def InPhi {e : ℕ} (g : AuxGal e) : Prop := g.1 = 1

/-- The translation `p_t (1, j, h) = (0, j + 1, h + t)`, as a map on all of `𝒢`. -/
def pT {e : ℕ} (t : AuxH e) (g : AuxGal e) : AuxGal e :=
  g * (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, t)

/-- The value `χ_ψ(r)` of the primitive character that induces `ψ`. -/
def chiPrimVal (ψ : AuxGal e →* ℂˣ) (r : ℕ) : ℂ :=
  (chiPsi q d e ψ).primitiveCharacter (r : ZMod (chiPsi q d e ψ).conductor)

/-- The left side of `eq:field-frobenius`:
`μ_r(g) = (1/4n) ∑_ψ conj ψ(g) χ_ψ(r)`. -/
def frobMass (r : ℕ) (g : AuxGal e) : ℝ :=
  (∑ᶠ ψ : AuxGal e →* ℂˣ, starRingEnd ℂ (ψ g : ℂ) * chiPrimVal q d e ψ r).re / (4 * 2 ^ e)

/-- `F_y(g) = (1/4n) ∑_ψ conj ψ(g) G_{χ_ψ}(y)`. -/
def Fy (y : ℝ) (g : AuxGal e) : ℝ :=
  (∑ᶠ ψ : AuxGal e →* ℂˣ, starRingEnd ℂ (ψ g : ℂ) * Gprim (chiPsi q d e ψ) y).re / (4 * 2 ^ e)

/-- `λ₁ = L'(1, χ_{-d}) / L(1, χ_{-d})`. -/
def lambdaOne : ℝ :=
  (deriv (DirichletCharacter.LFunction (chiNeg d)) 1 /
    DirichletCharacter.LFunction (chiNeg d) 1).re

/-- `G_{χ_ψ}` for the four characters trivial on `H`. -/
lemma Gprim_fourChar (hqd : AuxPrimes q d) (y : ℝ) :
    Gprim (chiPsi q d e (fourChar e (false, false))) y = (G y : ℂ) ∧
    Gprim (chiPsi q d e (fourChar e (true, false))) y = Geta (chiNeg d) y ∧
    Gprim (chiPsi q d e (fourChar e (false, true))) y = Geta (chiNeg q) y ∧
    Gprim (chiPsi q d e (fourChar e (true, true))) y = Geta (chiNegProd q d) y := by
  have hq2 : q ≠ 2 := by have := hqd.q_mod; omega
  have hd2 : d ≠ 2 := by have := hqd.d_mod; omega
  have hq1 : q ≠ 1 := by have := hqd.q_mod; omega
  have hd1 : d ≠ 1 := by have := hqd.d_mod; omega
  have hqd1 : q * d ≠ 1 := by
    intro h; exact hq1 (Nat.eq_one_of_mul_eq_one_right h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : fourChar e (false, false) = 1 := by
      refine MonoidHom.ext fun g => ?_
      simp [fourChar, signChar_apply, bsgn]
    rw [h1, chiPsi_one, Gprim_one]
  · rw [chiPsi_d, Gprim_changeLevel, Gprim_of_isPrimitive _ (chiNeg_isPrimitive d hd2) hd1]
  · rw [chiPsi_q, Gprim_changeLevel, Gprim_of_isPrimitive _ (chiNeg_isPrimitive q hq2) hq1]
  · rw [chiPsi_qd, Gprim_changeLevel,
      Gprim_of_isPrimitive _ (chiNegProd_isPrimitive q d hqd.ne hq2 hd2) hqd1]

/-- `eq:field-projection`:
`4 ∑_h F_y(1,0,h) = G(y) + G_{χ_{-q}}(y) - G_{χ_{-d}}(y) - G_{χ_{-q}χ_{-d}}(y)`. -/
theorem field_projection (hqd : AuxPrimes q d) (he : 1 ≤ e) (y : ℝ) :
    4 * ∑ h : AuxH e, Fy q d e y (Multiplicative.ofAdd 1, 1, h) =
      G y + (Geta (chiNeg q) y).re - (Geta (chiNeg d) y).re -
        (Geta (chiNegProd q d) y).re := by
  have : Fintype (AuxGal e →* ℂˣ) := Fintype.ofFinite _
  set Gp : (AuxGal e →* ℂˣ) → ℂ := fun ψ => Gprim (chiPsi q d e ψ) y with hGp
  set g₀ : AuxGal e := (Multiplicative.ofAdd 1, 1, 1) with hg₀
  have hcard : (Fintype.card (AuxH e) : ℂ) = ((2 ^ e : ℝ) : ℂ) := by
    have := (auxH_cyclic_card e he).2
    rw [Nat.card_eq_fintype_card] at this
    rw [this]; push_cast; rfl
  -- orthogonality on `H`
  have horth : ∀ ψ : AuxGal e →* ℂˣ,
      ∑ h : AuxH e, starRingEnd ℂ ((ψ (inclH e h) : ℂˣ) : ℂ) =
        if ψ.comp (inclH e) = 1 then ((2 ^ e : ℝ) : ℂ) else 0 := by
    intro ψ
    split_ifs with h1
    · have h2 : ∀ h : AuxH e, ψ (inclH e h) = 1 := fun h => DFunLike.congr_fun h1 h
      simp only [h2, Units.val_one, map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one]
      exact hcard
    · rw [← map_sum]
      have h3 := sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (ψ.comp (inclH e))) (fun h => h1 (by
        refine MonoidHom.ext fun x => Units.ext ?_
        simpa using DFunLike.congr_fun h x))
      simp only [MonoidHom.comp_apply, Units.coeHom_apply] at h3
      rw [h3, map_zero]
  -- each `F_y(1,0,h)` as a sum over characters
  have hF : ∀ h : AuxH e, Fy q d e y (Multiplicative.ofAdd 1, 1, h) =
      (∑ ψ : AuxGal e →* ℂˣ, starRingEnd ℂ ((ψ g₀ : ℂˣ) : ℂ) *
        starRingEnd ℂ ((ψ (inclH e h) : ℂˣ) : ℂ) * Gp ψ).re / (4 * 2 ^ e) := by
    intro h
    unfold Fy
    rw [finsum_eq_sum_of_fintype]
    congr 2
    refine Finset.sum_congr rfl fun ψ _ => ?_
    have hdec : ((Multiplicative.ofAdd 1, 1, h) : AuxGal e) = g₀ * inclH e h := by
      simp [hg₀, inclH]
    rw [hdec, map_mul, Units.val_mul, map_mul]
  have hinner : ∀ ψ : AuxGal e →* ℂˣ,
      ∑ h : AuxH e, starRingEnd ℂ ((ψ g₀ : ℂˣ) : ℂ) *
        starRingEnd ℂ ((ψ (inclH e h) : ℂˣ) : ℂ) * Gp ψ =
      starRingEnd ℂ ((ψ g₀ : ℂˣ) : ℂ) *
        (if ψ.comp (inclH e) = 1 then ((2 ^ e : ℝ) : ℂ) else 0) * Gp ψ := by
    intro ψ
    rw [← horth ψ, Finset.mul_sum, Finset.sum_mul]
  -- only the four characters trivial on `H` contribute
  have hfour : ∑ ψ : AuxGal e →* ℂˣ, starRingEnd ℂ ((ψ g₀ : ℂˣ) : ℂ) *
        (if ψ.comp (inclH e) = 1 then ((2 ^ e : ℝ) : ℂ) else 0) * Gp ψ =
      ((2 ^ e : ℝ) : ℂ) * ∑ x : Bool × Bool,
        starRingEnd ℂ ((fourChar e x g₀ : ℂˣ) : ℂ) * Gp (fourChar e x) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fourChar e)))
      (fun ψ _ hψ => by
        have hne : ψ.comp (inclH e) ≠ 1 := fun h1 => by
          obtain ⟨x, hx⟩ := exists_fourChar e h1
          exact hψ (Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx⟩)
        simp [hne]),
      Finset.sum_image (fun x _ x' _ h => fourChar_injective e h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [fourChar_comp_inclH, ↓reduceIte]
    ring
  have hval : ∑ x : Bool × Bool,
        starRingEnd ℂ ((fourChar e x g₀ : ℂˣ) : ℂ) * Gp (fourChar e x) =
      (G y : ℂ) + Geta (chiNeg q) y - Geta (chiNeg d) y - Geta (chiNegProd q d) y := by
    obtain ⟨h00, h10, h01, h11⟩ := Gprim_fourChar q d e hqd y
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hGp, hg₀, fourChar_g0, h00, h10, h01, h11]
    simp
    ring
  simp_rw [hF]
  rw [← Finset.sum_div, ← Complex.re_sum, Finset.sum_comm]
  simp_rw [hinner]
  rw [hfour, hval, Complex.re_ofReal_mul]
  have h2 : (0 : ℝ) < 2 ^ e := by positivity
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  field_simp

end FieldData

/-! ## The excess at one shift -/

section Excess

variable (q d e : ℕ) [Fact q.Prime] [Fact d.Prime]

/-- The prime-power sum at one place:
`∑_r Λ(r) μ_r(g) (a/r - w)_+`, a finite sum since the terms vanish for `r > a/w`. -/
def placeSum (a w : ℝ) (g : AuxGal e) : ℝ :=
  ∑ r ∈ Finset.Icc 1 ⌊a / w⌋₊,
    ArithmeticFunction.vonMangoldt r * frobMass q d e r g * max (a / r - w) 0

/-- `log w̄_j = (1/f) ∑_{ρ ∈ Φ} log w_j(ρ)` with `f = |Φ| = 2n`. -/
def logBarPhi {e m : ℕ} (w : Fin m → AuxGal e → ℝ) (j : Fin m) : ℝ :=
  (∑ ρ : AuxGal e, if InPhi ρ then Real.log (w j ρ) else 0) / (2 * 2 ^ e)

/-- The excess of §3 for the weights `a_t` (`t ∈ T`) and the nodes `w_j(ρ)` (`ρ ∈ Φ`):
`D = ∑_{j,t} [S_{jt} - a_t (log(a_t / w̄_j) - 1 - γ + λ₁)]`, with
`S_{jt} = 2 ∑_{g ∉ Φ} ∑_r Λ(r) μ_r(g) (a_t/r - w_j(p_t g))_+`. -/
def excess {m : ℕ} (T : Finset (AuxH e)) (a : AuxH e → ℝ) (w : Fin m → AuxGal e → ℝ) : ℝ :=
  ∑ j : Fin m, ∑ t ∈ T,
    (2 * (∑ g : AuxGal e, if InPhi g then 0 else placeSum q d e (a t) (w j (pT t g)) g)
      - a t * (Real.log (a t / Real.exp (logBarPhi w j)) - 1
          - Real.eulerMascheroniConstant + lambdaOne d))

/-- The thick places `(0, 1, s)` with `s ∈ T₂ + u₀`. -/
def IsThick {e : ℕ} (T₂ : Finset (AuxH e)) (u₀ : AuxH e) (ρ : AuxGal e) : Prop :=
  ρ.1 = 1 ∧ ρ.2.1 = Multiplicative.ofAdd 1 ∧ ρ.2.2 * u₀⁻¹ ∈ T₂

/-- `eq:weight-ranges`, with `b = exp(x^ε)` and `Z = exp(x^{ε/3})`. The nodes are positive on
`Φ`. -/
def WeightRanges (ε x : ℝ) {e m : ℕ} (T₂ T : Finset (AuxH e)) (u₀ : AuxH e)
    (a : AuxH e → ℝ) (w : Fin m → AuxGal e → ℝ) : Prop :=
  (∀ t ∈ T, |a t / Real.exp (x ^ ε) - x| ≤ x⁻¹) ∧
  ∀ j : Fin m, ∀ ρ : AuxGal e, InPhi ρ →
    0 < w j ρ ∧
    (IsThick T₂ u₀ ρ →
      Real.exp (x ^ ε) ≤ w j ρ ∧ w j ρ ≤ Real.exp (x ^ ε) * (1 + x ^ (-2 : ℝ))) ∧
    (¬ IsThick T₂ u₀ ρ → w j ρ ≤ 2 * x * Real.exp (x ^ ε) / Real.exp (x ^ (ε / 3)))

/-- The conclusion of `lem:weight-count` at the scale `x`, with `n = 2^e`, `p = x^{-ε/8}`,
`δ₂ = N₂/n` and `κ = (12 log n / (p N₂))^{1/2}`. -/
def WeightCount (ε x : ℝ) {e : ℕ} (T₂ T : Finset (AuxH e)) : Prop :=
  x ^ (-(ε / 8)) * 2 ^ e / 2 ≤ T.card ∧ (T.card : ℝ) ≤ 2 * x ^ (-(ε / 8)) * 2 ^ e ∧
  ∀ s : AuxH e, |(transCount T₂ T s : ℝ) / (T.card * ((T₂.card : ℝ) / 2 ^ e)) - 1| ≤
    4 * Real.sqrt (12 * Real.log (2 ^ e) / (x ^ (-(ε / 8)) * T₂.card))

/-- `Q = N_T m b δ₂ / 2`. -/
def Qnorm (ε x : ℝ) {e : ℕ} (m : ℕ) (T₂ T : Finset (AuxH e)) : ℝ :=
  T.card * m * Real.exp (x ^ ε) * ((T₂.card : ℝ) / 2 ^ e) / 2

/-- The conclusion of `prop:field-window` for the primes `q, d` on the window `[U, U^J]`:
`eq:field-window-bound` and `eq:field-large-arguments`. This is the body of `field_window`. -/
def FieldWindowAt (ε J U : ℝ) (q d : ℕ) [Fact q.Prime] [Fact d.Prime] : Prop :=
  AuxPrimes q d ∧
  (∀ y ∈ Set.Icc U (U ^ J),
    ‖Geta (chiNeg q) y‖ ≤ y ^ (1 / 2 + ε) ∧
    ‖Geta (chiNeg d) y‖ ≤ y ^ (1 / 2 + ε) ∧
    ‖Geta (chiNegProd q d) y‖ ≤ y ^ (1 / 2 + ε)) ∧
  ∀ x ∈ Set.Icc U (U ^ J), ∀ e : ℕ, IsLeastPowTwoExp e (x ^ (2 + 8 * ε)) →
    ∀ ψ : AuxGal e →* ℂˣ, ∀ y : ℝ, Real.exp (x ^ (ε / 3)) / 3 ≤ y →
      ‖Gprim (chiPsi q d e ψ) y‖ / y ≤ Real.exp (-(x ^ (ε / 8)))

end Excess

end JustRH
