import JustRHLean.Weights

/-!
# JustRH, Section 5: `prop:one-shift`

Theorem `JustRH.one_shift` proves Proposition 5.2 of Paper 1.

* `Gprim_formula`, `Fy_formula`: `F_y(g) = ∑_{r ≤ y} Λ(r) μ_r(g) (y/r - 1) + y c_g - (y log y) t_g`
  with `t_g = 1/(4n)` (`tG_eq`).
* `sum_cG_notPhi`: `2 ∑_{g ∉ Φ} c_g = 1 + γ - λ₁`.
* `excess_eq`: `eq:weight-excess`, `D = 2 ∑_{j,t} a_t ∑_{g ∉ Φ} K_{y_{jtg}}(g)`.
* `sum_frobMass`, `frobMass_nonneg`: `∑_g μ_r(g) = 1` and `μ_{p^k}(g) ≥ 0`, the two facts used
  from `eq:field-frobenius`.
* `abs_Fy_le`, `sum_abs_Ker_le`, `sum_abs_Ker_sub_le`: the bound at thin places,
  `eq:weight-variation`, and the comparison of `K_y` with `K_x` at thick places.
* `pair_bound`, `one_shift_bound`: the error for one pair `(j, t)` and the deterministic form of
  `eq:one-shift`.
* `one_shift`: the proposition, with `ε` and `J` fixed before the error threshold and the field
  data of the window taken through `FieldWindowAt`.
-/

noncomputable section

namespace JustRH

open DirichletCharacter

attribute [local instance] Classical.propDecidable

section Kernel

variable (q d e : ℕ) [Fact q.Prime] [Fact d.Prime]

/-- `1 + γ` for the trivial character and `L'(1, χ_ψ)/L(1, χ_ψ)` otherwise. -/
def ellPsi (ψ : AuxGal e →* ℂˣ) : ℂ :=
  haveI : NeZero (chiPsi q d e ψ).conductor := ⟨(chiPsi q d e ψ).conductor_ne_zero⟩
  if (chiPsi q d e ψ).conductor = 1 then ((1 + Real.eulerMascheroniConstant : ℝ) : ℂ)
  else deriv (LFunction (chiPsi q d e ψ).primitiveCharacter) 1 /
    LFunction (chiPsi q d e ψ).primitiveCharacter 1

/-- `1` for the trivial character and `0` otherwise. -/
def tauPsi (ψ : AuxGal e →* ℂˣ) : ℂ := if (chiPsi q d e ψ).conductor = 1 then 1 else 0

lemma isUnit_of_level_one {N : ℕ} (h : N = 1) (a : ZMod N) : IsUnit a := by
  subst h; exact isUnit_of_subsingleton a

/-- `G_{χ_ψ}(y) = ∑_{r ≤ y} Λ(r) χ_ψ(r) (y/r - 1) + y ℓ_ψ - τ_ψ y log y`. -/
lemma Gprim_formula (ψ : AuxGal e →* ℂˣ) (y : ℝ) :
    Gprim (chiPsi q d e ψ) y =
      (∑ r ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt r : ℂ) * chiPrimVal q d e ψ r *
        ((y / r - 1 : ℝ) : ℂ)) + y * ellPsi q d e ψ - tauPsi q d e ψ * ((y * Real.log y : ℝ) : ℂ) := by
  unfold Gprim ellPsi tauPsi
  split_ifs with h
  · have hval : ∀ r : ℕ, chiPrimVal q d e ψ r = 1 := by
      intro r
      unfold chiPrimVal
      rw [level_one' (chiPsi q d e ψ).primitiveCharacter h,
        MulChar.one_apply (isUnit_of_level_one h _)]
    simp only [hval, mul_one, one_mul, G]
    push_cast
    ring
  · unfold Geta chiPrimVal
    simp

/-- `c_g = (1/4n) Re ∑_ψ conj ψ(g) ℓ_ψ`. -/
def cG (g : AuxGal e) : ℝ :=
  (∑ᶠ ψ : AuxGal e →* ℂˣ, starRingEnd ℂ (ψ g : ℂ) * ellPsi q d e ψ).re / (4 * 2 ^ e)

/-- `t_g = (1/4n) Re ∑_ψ conj ψ(g) τ_ψ`. -/
def tG (g : AuxGal e) : ℝ :=
  (∑ᶠ ψ : AuxGal e →* ℂˣ, starRingEnd ℂ (ψ g : ℂ) * tauPsi q d e ψ).re / (4 * 2 ^ e)

/-- `F_y(g) = ∑_{r ≤ y} Λ(r) μ_r(g) (y/r - 1) + y c_g - (y log y) t_g`. -/
lemma Fy_formula (y : ℝ) (g : AuxGal e) :
    Fy q d e y g =
      (∑ r ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt r * frobMass q d e r g *
        (y / r - 1)) + y * cG q d e g - y * Real.log y * tG q d e g := by
  have : Fintype (AuxGal e →* ℂˣ) := Fintype.ofFinite _
  set S : ℕ → ℂ := fun r =>
    ∑ ψ : AuxGal e →* ℂˣ, starRingEnd ℂ (ψ g : ℂ) * chiPrimVal q d e ψ r with hS
  set E : ℂ := ∑ ψ : AuxGal e →* ℂˣ, starRingEnd ℂ (ψ g : ℂ) * ellPsi q d e ψ with hE
  set Tt : ℂ := ∑ ψ : AuxGal e →* ℂˣ, starRingEnd ℂ (ψ g : ℂ) * tauPsi q d e ψ with hTt
  have hterm : ∀ ψ : AuxGal e →* ℂˣ, starRingEnd ℂ (ψ g : ℂ) * Gprim (chiPsi q d e ψ) y =
      (∑ r ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.vonMangoldt r * (y / r - 1) : ℝ) : ℂ) *
        (starRingEnd ℂ (ψ g : ℂ) * chiPrimVal q d e ψ r)) +
      (y : ℂ) * (starRingEnd ℂ (ψ g : ℂ) * ellPsi q d e ψ) -
      ((y * Real.log y : ℝ) : ℂ) * (starRingEnd ℂ (ψ g : ℂ) * tauPsi q d e ψ) := by
    intro ψ
    rw [Gprim_formula, mul_sub, mul_add, Finset.mul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        push_cast; ring
      · ring
    · ring
  have hsum : ∑ ψ : AuxGal e →* ℂˣ, starRingEnd ℂ (ψ g : ℂ) * Gprim (chiPsi q d e ψ) y =
      (∑ r ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.vonMangoldt r * (y / r - 1) : ℝ) : ℂ) * S r) +
      (y : ℂ) * E - ((y * Real.log y : ℝ) : ℂ) * Tt := by
    rw [Finset.sum_congr rfl (fun ψ _ => hterm ψ), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_comm, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
  have hfrob : ∀ r : ℕ, frobMass q d e r g = (S r).re / (4 * 2 ^ e) := fun r => by
    simp only [frobMass, finsum_eq_sum_of_fintype, hS]
  have hc : cG q d e g = E.re / (4 * 2 ^ e) := by simp only [cG, finsum_eq_sum_of_fintype, hE]
  have ht : tG q d e g = Tt.re / (4 * 2 ^ e) := by simp only [tG, finsum_eq_sum_of_fintype, hTt]
  have hFy : Fy q d e y g =
      (∑ ψ : AuxGal e →* ℂˣ, starRingEnd ℂ (ψ g : ℂ) * Gprim (chiPsi q d e ψ) y).re /
        (4 * 2 ^ e) := by simp only [Fy, finsum_eq_sum_of_fintype]
  rw [hFy, hsum, hc, ht, Complex.sub_re, Complex.add_re, Complex.re_sum]
  simp only [hfrob, Complex.re_ofReal_mul]
  rw [sub_div, add_div, Finset.sum_div]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      ring
    · ring
  · ring

/-! ### The trivial character -/

lemma chiPsi_eq_one_iff (hqd : AuxPrimes q d) (ψ : AuxGal e →* ℂˣ) :
    chiPsi q d e ψ = 1 ↔ ψ = 1 := by
  constructor
  · intro h
    refine MonoidHom.ext fun g => ?_
    obtain ⟨a, rfl⟩ := coordHom_surjective q d e hqd g
    have h1 : chiPsi q d e ψ a = 1 := by rw [h, MulChar.one_apply_coe]
    rw [chiPsi, MulChar.ofUnitHom_coe] at h1
    exact Units.ext (by simpa using h1)
  · rintro rfl; exact chiPsi_one q d e

lemma conductor_chiPsi_eq_one_iff (hqd : AuxPrimes q d) (ψ : AuxGal e →* ℂˣ) :
    (chiPsi q d e ψ).conductor = 1 ↔ ψ = 1 := by
  rw [← eq_one_iff_conductor_eq_one, chiPsi_eq_one_iff q d e hqd]

/-- `t_g = 1/(4n)`. -/
lemma tG_eq (hqd : AuxPrimes q d) (g : AuxGal e) : tG q d e g = 1 / (4 * 2 ^ e) := by
  have : Fintype (AuxGal e →* ℂˣ) := Fintype.ofFinite _
  unfold tG tauPsi
  rw [finsum_eq_sum_of_fintype, Finset.sum_eq_single (1 : AuxGal e →* ℂˣ)]
  · simp [(conductor_chiPsi_eq_one_iff q d e hqd 1).2 rfl]
  · intro ψ _ hψ
    have : ¬ (chiPsi q d e ψ).conductor = 1 := fun h =>
      hψ ((conductor_chiPsi_eq_one_iff q d e hqd ψ).1 h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Sums over `Φ` and its complement -/

lemma univ_mulZ2 : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, Multiplicative.ofAdd 1} := by
  ext i
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact two_cases i

lemma sum_mulZ2 {M : Type*} [AddCommMonoid M] (f : Multiplicative (ZMod 2) → M) :
    ∑ i, f i = f 1 + f (Multiplicative.ofAdd 1) := by
  rw [univ_mulZ2, Finset.sum_pair ofAdd_one_ne_one.symm]

lemma sum_notPhi (f : AuxGal e → ℝ) :
    (∑ g : AuxGal e, if InPhi g then 0 else f g) =
      ∑ k : Multiplicative (ZMod 2) × AuxH e, f (Multiplicative.ofAdd 1, k) := by
  rw [Fintype.sum_prod_type, sum_mulZ2]
  simp [InPhi]

lemma sum_Phi (f : AuxGal e → ℝ) :
    (∑ g : AuxGal e, if InPhi g then f g else 0) =
      ∑ k : Multiplicative (ZMod 2) × AuxH e, f (1, k) := by
  rw [Fintype.sum_prod_type, sum_mulZ2]
  simp [InPhi]

lemma card_half (he : 1 ≤ e) :
    Fintype.card (Multiplicative (ZMod 2) × AuxH e) = 2 * 2 ^ e := by
  have := (auxH_cyclic_card e he).2
  rw [Nat.card_eq_fintype_card] at this
  rw [Fintype.card_prod, this, Fintype.card_multiplicative, ZMod.card]

/-! ### `2 ∑_{g ∉ Φ} c_g = 1 + γ - λ₁` -/

lemma exists_fourChar_of_inr {ψ : AuxGal e →* ℂˣ}
    (hψ : ψ.comp (MonoidHom.inr (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2) × AuxH e)) = 1) :
    ∃ a : Bool, fourChar e (a, false) = ψ := by
  have h1 : ψ.comp (inclH e) = 1 := by
    refine MonoidHom.ext fun h => ?_
    exact DFunLike.congr_fun hψ ((MonoidHom.inr (Multiplicative (ZMod 2)) (AuxH e)) h)
  obtain ⟨⟨a, b⟩, hx⟩ := exists_fourChar e h1
  have h2 : ψ ((1, Multiplicative.ofAdd 1, 1) : AuxGal e) = 1 :=
    DFunLike.congr_fun hψ ((Multiplicative.ofAdd 1, 1) : Multiplicative (ZMod 2) × AuxH e)
  rw [← hx] at h2
  simp only [fourChar, signChar_apply, map_one, one_mul, bsgn_gen] at h2
  cases b
  · exact ⟨a, hx⟩
  · exact absurd h2 (by simp)

lemma ellPsi_trivial (hqd : AuxPrimes q d) :
    ellPsi q d e (fourChar e (false, false)) = ((1 + Real.eulerMascheroniConstant : ℝ) : ℂ) := by
  have h1 : fourChar e (false, false) = 1 := by
    refine MonoidHom.ext fun g => ?_
    simp [fourChar, signChar_apply, bsgn]
  unfold ellPsi
  split_ifs with h
  · rfl
  · exact absurd ((conductor_chiPsi_eq_one_iff q d e hqd _).2 h1) h

lemma ellPsi_d (hqd : AuxPrimes q d) :
    ellPsi q d e (fourChar e (true, false)) =
      deriv (LFunction (chiNeg d)) 1 / LFunction (chiNeg d) 1 := by
  have hne : ¬ (chiPsi q d e (fourChar e (true, false))).conductor = 1 := by
    intro h
    have h1 := (conductor_chiPsi_eq_one_iff q d e hqd _).1 h
    have h2 := DFunLike.congr_fun h1 ((Multiplicative.ofAdd 1, 1, 1) : AuxGal e)
    simp only [fourChar, signChar_apply, map_one, mul_one, bsgn_gen, MonoidHom.one_apply] at h2
    simp at h2
  have hfl : ⌊(1 / 2 : ℝ)⌋₊ = 0 := by norm_num
  have h3 := Gprim_formula q d e (fourChar e (true, false)) (1 / 2)
  rw [(Gprim_fourChar q d e hqd (1 / 2)).2.1] at h3
  have hτ : tauPsi q d e (fourChar e (true, false)) = 0 := by
    unfold tauPsi
    split_ifs
    rfl
  rw [hτ, hfl] at h3
  unfold Geta at h3
  rw [hfl] at h3
  simp only [zero_lt_one, Finset.Icc_eq_empty_of_lt, Finset.sum_empty, zero_add, zero_mul,
    sub_zero] at h3
  have h2 : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
  exact (mul_left_cancel₀ h2 h3).symm

/-- `2 ∑_{g ∉ Φ} c_g = 1 + γ - λ₁`. -/
lemma sum_cG_notPhi (hqd : AuxPrimes q d) (he : 1 ≤ e) :
    2 * ∑ k : Multiplicative (ZMod 2) × AuxH e, cG q d e (Multiplicative.ofAdd 1, k) =
      1 + Real.eulerMascheroniConstant - lambdaOne d := by
  have : Fintype (AuxGal e →* ℂˣ) := Fintype.ofFinite _
  set incl : Multiplicative (ZMod 2) × AuxH e →* AuxGal e :=
    MonoidHom.inr (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2) × AuxH e) with hincl
  set g₀ : AuxGal e := (Multiplicative.ofAdd 1, 1, 1) with hg₀
  have hcard : (Fintype.card (Multiplicative (ZMod 2) × AuxH e) : ℂ) = ((2 * 2 ^ e : ℝ) : ℂ) := by
    rw [card_half e he]; push_cast; rfl
  have horth : ∀ ψ : AuxGal e →* ℂˣ,
      ∑ k : Multiplicative (ZMod 2) × AuxH e, starRingEnd ℂ ((ψ (incl k) : ℂˣ) : ℂ) =
        if ψ.comp incl = 1 then ((2 * 2 ^ e : ℝ) : ℂ) else 0 := by
    intro ψ
    split_ifs with h1
    · have h2 : ∀ k, ψ (incl k) = 1 := fun k => DFunLike.congr_fun h1 k
      simp only [h2, Units.val_one, map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one]
      exact hcard
    · rw [← map_sum]
      have h3 := sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (ψ.comp incl)) (fun h => h1 (by
        refine MonoidHom.ext fun x => Units.ext ?_
        simpa using DFunLike.congr_fun h x))
      simp only [MonoidHom.comp_apply, Units.coeHom_apply] at h3
      rw [h3, map_zero]
  have hc : ∀ k : Multiplicative (ZMod 2) × AuxH e, cG q d e (Multiplicative.ofAdd 1, k) =
      (∑ ψ : AuxGal e →* ℂˣ, starRingEnd ℂ ((ψ g₀ : ℂˣ) : ℂ) *
        starRingEnd ℂ ((ψ (incl k) : ℂˣ) : ℂ) * ellPsi q d e ψ).re / (4 * 2 ^ e) := by
    intro k
    unfold cG
    rw [finsum_eq_sum_of_fintype]
    congr 2
    refine Finset.sum_congr rfl fun ψ _ => ?_
    have hdec : ((Multiplicative.ofAdd 1, k) : AuxGal e) = g₀ * incl k := by
      simp [hg₀, hincl]
    rw [hdec, map_mul, Units.val_mul, map_mul]
  have hinner : ∀ ψ : AuxGal e →* ℂˣ,
      ∑ k : Multiplicative (ZMod 2) × AuxH e, starRingEnd ℂ ((ψ g₀ : ℂˣ) : ℂ) *
        starRingEnd ℂ ((ψ (incl k) : ℂˣ) : ℂ) * ellPsi q d e ψ =
      starRingEnd ℂ ((ψ g₀ : ℂˣ) : ℂ) *
        (if ψ.comp incl = 1 then ((2 * 2 ^ e : ℝ) : ℂ) else 0) * ellPsi q d e ψ := by
    intro ψ
    rw [← horth ψ, Finset.mul_sum, Finset.sum_mul]
  have htwo : ∑ ψ : AuxGal e →* ℂˣ, starRingEnd ℂ ((ψ g₀ : ℂˣ) : ℂ) *
        (if ψ.comp incl = 1 then ((2 * 2 ^ e : ℝ) : ℂ) else 0) * ellPsi q d e ψ =
      ((2 * 2 ^ e : ℝ) : ℂ) * ∑ a : Bool,
        starRingEnd ℂ ((fourChar e (a, false) g₀ : ℂˣ) : ℂ) * ellPsi q d e (fourChar e (a, false)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun a : Bool => fourChar e (a, false)))
      (fun ψ _ hψ => by
        have hne : ψ.comp incl ≠ 1 := fun h1 => by
          obtain ⟨a, ha⟩ := exists_fourChar_of_inr e h1
          exact hψ (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
        simp [hne]),
      Finset.sum_image (fun a _ a' _ h => by simpa using fourChar_injective e h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : (fourChar e (a, false)).comp incl = 1 := by
      refine MonoidHom.ext fun k => ?_
      simp [fourChar, signChar_apply, bsgn, hincl]
    simp only [h1, ↓reduceIte]
    ring
  have hval : ∑ a : Bool, starRingEnd ℂ ((fourChar e (a, false) g₀ : ℂˣ) : ℂ) *
        ellPsi q d e (fourChar e (a, false)) =
      ((1 + Real.eulerMascheroniConstant : ℝ) : ℂ) -
        deriv (LFunction (chiNeg d)) 1 / LFunction (chiNeg d) 1 := by
    simp only [Fintype.sum_bool, hg₀, fourChar_g0, ellPsi_trivial q d e hqd, ellPsi_d q d e hqd]
    simp
    ring
  simp_rw [hc]
  rw [← Finset.sum_div, ← Complex.re_sum, Finset.sum_comm]
  simp_rw [hinner]
  rw [htwo, hval, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
  have h2 : (0 : ℝ) < 2 ^ e := by positivity
  unfold lambdaOne
  field_simp
  ring

/-! ### The excess in terms of `K_y(g) = F_y(g)/y` (`eq:weight-excess`) -/

/-- The prime-power sum at one place: `∑_r Λ(r) μ_r(g) (a/r - w)_+ = a (K_y(g) - c_g + t_g log y)`
with `y = a/w`. -/
lemma placeSum_eq (a w : ℝ) (ha : 0 < a) (hw : 0 < w) (g : AuxGal e) :
    placeSum q d e a w g =
      a * (Fy q d e (a / w) g / (a / w) - cG q d e g + tG q d e g * Real.log (a / w)) := by
  have hy : 0 < a / w := div_pos ha hw
  rw [Fy_formula]
  unfold placeSum
  have h1 : ∀ r ∈ Finset.Icc 1 ⌊a / w⌋₊,
      ArithmeticFunction.vonMangoldt r * frobMass q d e r g * max (a / r - w) 0 =
      a * (ArithmeticFunction.vonMangoldt r * frobMass q d e r g * (a / w / r - 1) / (a / w)) := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.1 hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
    have hle : (r : ℝ) ≤ a / w := (Nat.le_floor_iff hy.le).1 hr2
    have hnn : 0 ≤ a / r - w := by
      rw [sub_nonneg, le_div_iff₀ hr0]
      rw [le_div_iff₀ hw] at hle
      linarith
    rw [max_eq_left hnn]
    field_simp
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← Finset.sum_div]
  field_simp
  ring

/-- `eq:weight-excess`: `D = 2 ∑_{j,t} a_t ∑_{g ∉ Φ} K_{y_{jtg}}(g)` with
`y_{jtg} = a_t / w_j(p_t g)`. -/
theorem excess_eq (hqd : AuxPrimes q d) (he : 1 ≤ e) {m : ℕ} (T : Finset (AuxH e))
    (a : AuxH e → ℝ) (w : Fin m → AuxGal e → ℝ) (ha : ∀ t ∈ T, 0 < a t)
    (hw : ∀ j : Fin m, ∀ ρ : AuxGal e, InPhi ρ → 0 < w j ρ) :
    excess q d e T a w =
      2 * ∑ j : Fin m, ∑ t ∈ T, a t * ∑ g : AuxGal e,
        if InPhi g then 0 else Fy q d e (a t / w j (pT t g)) g / (a t / w j (pT t g)) := by
  unfold excess
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hat := ha t ht
  have hpT : ∀ k : Multiplicative (ZMod 2) × AuxH e,
      pT t ((Multiplicative.ofAdd 1, k) : AuxGal e) = (1, k * (Multiplicative.ofAdd 1, t)) := by
    intro k
    simp [pT, ofAdd_one_mul_self]
  have hwpos : ∀ k : Multiplicative (ZMod 2) × AuxH e,
      0 < w j ((1, k * (Multiplicative.ofAdd 1, t)) : AuxGal e) := fun k => hw j _ rfl
  rw [sum_notPhi, sum_notPhi]
  simp only [hpT]
  have hP : ∀ k : Multiplicative (ZMod 2) × AuxH e,
      placeSum q d e (a t) (w j ((1, k * (Multiplicative.ofAdd 1, t)) : AuxGal e))
        (Multiplicative.ofAdd 1, k) =
      a t * (Fy q d e (a t / w j ((1, k * (Multiplicative.ofAdd 1, t)) : AuxGal e))
          (Multiplicative.ofAdd 1, k) / (a t / w j ((1, k * (Multiplicative.ofAdd 1, t)) : AuxGal e))) -
        a t * cG q d e (Multiplicative.ofAdd 1, k) +
        a t / (4 * 2 ^ e) * Real.log (a t) -
        a t / (4 * 2 ^ e) *
          Real.log (w j ((1, k * (Multiplicative.ofAdd 1, t)) : AuxGal e)) := by
    intro k
    rw [placeSum_eq q d e _ _ hat (hwpos k), tG_eq q d e hqd,
      Real.log_div hat.ne' (hwpos k).ne']
    ring
  simp only [hP, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- the three sums
  have hC := sum_cG_notPhi q d e hqd he
  have hcardR : ((Finset.univ : Finset (Multiplicative (ZMod 2) × AuxH e)).card : ℝ) = 2 * 2 ^ e := by
    rw [Finset.card_univ, card_half e he]; push_cast; rfl
  have hconst : ∑ _k : Multiplicative (ZMod 2) × AuxH e, Real.log (a t) =
      2 * 2 ^ e * Real.log (a t) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcardR]
  have hshift : ∑ k : Multiplicative (ZMod 2) × AuxH e,
      Real.log (w j ((1, k * (Multiplicative.ofAdd 1, t)) : AuxGal e)) =
      ∑ k : Multiplicative (ZMod 2) × AuxH e, Real.log (w j ((1, k) : AuxGal e)) :=
    Equiv.sum_comp (Equiv.mulRight ((Multiplicative.ofAdd 1, t) : Multiplicative (ZMod 2) × AuxH e))
      (fun k => Real.log (w j ((1, k) : AuxGal e)))
  have hbar : logBarPhi w j =
      (∑ k : Multiplicative (ZMod 2) × AuxH e, Real.log (w j ((1, k) : AuxGal e))) / (2 * 2 ^ e) := by
    unfold logBarPhi; rw [sum_Phi]
  rw [hconst, hshift, hbar, Real.log_div hat.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h2 : (0 : ℝ) < 2 ^ e := by positivity
  set SK := ∑ k : Multiplicative (ZMod 2) × AuxH e,
    Fy q d e (a t / w j ((1, k * (Multiplicative.ofAdd 1, t)) : AuxGal e))
      (Multiplicative.ofAdd 1, k) / (a t / w j ((1, k * (Multiplicative.ofAdd 1, t)) : AuxGal e))
  set SC := ∑ k : Multiplicative (ZMod 2) × AuxH e, cG q d e (Multiplicative.ofAdd 1, k)
  set SW := ∑ k : Multiplicative (ZMod 2) × AuxH e, Real.log (w j ((1, k) : AuxGal e))
  have hSC : SC = (1 + Real.eulerMascheroniConstant - lambdaOne d) / 2 := by linarith
  rw [hSC]
  field_simp
  ring

end Kernel

/-! ## The masses `μ_r(g)` of `eq:field-frobenius` -/

section FrobMass

variable (q d e : ℕ) [Fact q.Prime] [Fact d.Prime]

lemma card_auxGal (he : 1 ≤ e) : Fintype.card (AuxGal e) = 4 * 2 ^ e := by
  rw [Fintype.card_prod, card_half e he, Fintype.card_multiplicative, ZMod.card]
  ring

lemma chiPrimVal_one (hqd : AuxPrimes q d) (r : ℕ) : chiPrimVal q d e 1 r = 1 := by
  have h := (conductor_chiPsi_eq_one_iff q d e hqd 1).2 rfl
  unfold chiPrimVal
  rw [level_one' (chiPsi q d e 1).primitiveCharacter h,
    MulChar.one_apply (isUnit_of_level_one h _)]

/-- `∑_g μ_r(g) = 1`. -/
lemma sum_frobMass (hqd : AuxPrimes q d) (he : 1 ≤ e) (r : ℕ) :
    ∑ g : AuxGal e, frobMass q d e r g = 1 := by
  have : Fintype (AuxGal e →* ℂˣ) := Fintype.ofFinite _
  have horth : ∀ ψ : AuxGal e →* ℂˣ, ∑ g : AuxGal e, starRingEnd ℂ ((ψ g : ℂˣ) : ℂ) =
      if ψ = 1 then ((4 * 2 ^ e : ℝ) : ℂ) else 0 := by
    intro ψ
    split_ifs with h1
    · subst h1
      simp only [MonoidHom.one_apply, Units.val_one, map_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, card_auxGal e he]
      push_cast; rfl
    · rw [← map_sum]
      have h3 := sum_hom_units_eq_zero ((Units.coeHom ℂ).comp ψ) (fun h => h1 (by
        refine MonoidHom.ext fun x => Units.ext ?_
        simpa using DFunLike.congr_fun h x))
      simp only [MonoidHom.comp_apply, Units.coeHom_apply] at h3
      rw [h3, map_zero]
  unfold frobMass
  simp only [finsum_eq_sum_of_fintype]
  rw [← Finset.sum_div, ← Complex.re_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, horth]
  rw [Finset.sum_eq_single (1 : AuxGal e →* ℂˣ)]
  · rw [if_pos rfl, chiPrimVal_one q d e hqd, mul_one, Complex.ofReal_re]
    have h2 : (0 : ℝ) < 2 ^ e := by positivity
    field_simp
  · intro ψ _ hψ; simp [hψ]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A sum of the values at `h` of a finite set of characters closed under multiplication is a
nonnegative real number. -/
lemma sum_char_nonneg {Γ : Type*} [CommGroup Γ] (A : Finset (Γ →* ℂˣ))
    (hmul : ∀ ψ ∈ A, ∀ ψ' ∈ A, ψ * ψ' ∈ A) (h : Γ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∑ ψ ∈ A, ((ψ h : ℂˣ) : ℂ) = c := by
  by_cases hex : ∃ ψ₀ ∈ A, ψ₀ h ≠ 1
  · obtain ⟨ψ₀, hψ₀, hne⟩ := hex
    refine ⟨0, le_rfl, ?_⟩
    have himg : A.image (fun ψ => ψ₀ * ψ) = A := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro ψ hψ
        obtain ⟨ψ', hψ', rfl⟩ := Finset.mem_image.1 hψ
        exact hmul ψ₀ hψ₀ ψ' hψ'
      · rw [Finset.card_image_of_injective _ (mul_right_injective ψ₀)]
    have hS : ((ψ₀ h : ℂˣ) : ℂ) * ∑ ψ ∈ A, ((ψ h : ℂˣ) : ℂ) = ∑ ψ ∈ A, ((ψ h : ℂˣ) : ℂ) := by
      conv_rhs => rw [← himg]
      rw [Finset.sum_image (fun a _ b _ hab => mul_right_injective ψ₀ hab), Finset.mul_sum]
      exact Finset.sum_congr rfl fun ψ _ => by rw [MonoidHom.mul_apply, Units.val_mul]
    have hne' : ((ψ₀ h : ℂˣ) : ℂ) - 1 ≠ 0 := by
      intro h0
      exact hne (Units.ext (by simpa using sub_eq_zero.1 h0))
    have : (((ψ₀ h : ℂˣ) : ℂ) - 1) * ∑ ψ ∈ A, ((ψ h : ℂˣ) : ℂ) = 0 := by
      rw [sub_mul, hS, one_mul, sub_self]
    simpa using (mul_eq_zero.1 this).resolve_left hne'
  · push Not at hex
    refine ⟨A.card, Nat.cast_nonneg _, ?_⟩
    rw [Finset.sum_congr rfl (fun ψ hψ => by rw [hex ψ hψ, Units.val_one]), Finset.sum_const,
      nsmul_eq_mul, mul_one]
    push_cast; rfl

lemma chiPsi_mul (ψ ψ' : AuxGal e →* ℂˣ) :
    chiPsi q d e (ψ * ψ') = chiPsi q d e ψ * chiPsi q d e ψ' := by
  refine MulChar.ext fun a => ?_
  simp [chiPsi, MulChar.mul_apply]

/-- The value at `g` of a character of the finite group `𝒢` has conjugate `ψ(g⁻¹)`. -/
lemma conj_char (ψ : AuxGal e →* ℂˣ) (g : AuxGal e) :
    starRingEnd ℂ ((ψ g : ℂˣ) : ℂ) = ((ψ g⁻¹ : ℂˣ) : ℂ) := by
  have hpow : ((ψ g : ℂˣ) : ℂ) ^ Fintype.card (AuxGal e) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  have hnorm : ‖((ψ g : ℂˣ) : ℂ)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero
  rw [map_inv, Units.val_inv_eq_inv_val, Complex.inv_eq_conj hnorm]

/-- `μ_{p^k}(g) ≥ 0`, the sign in `eq:field-frobenius`. -/
lemma frobMass_nonneg {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (g : AuxGal e) :
    0 ≤ frobMass q d e (p ^ k) g := by
  have : Fintype (AuxGal e →* ℂˣ) := Fintype.ofFinite _
  set N := auxLevel q d e with hN
  have hN0 : N ≠ 0 := NeZero.ne N
  set N' := N / p ^ N.factorization p with hN'
  have hN'dvd : N' ∣ N := Nat.ordCompl_dvd N p
  have hN'0 : N' ≠ 0 := (Nat.ordCompl_pos p hN0).ne'
  have : NeZero N' := ⟨hN'0⟩
  have hcop : (p ^ k).Coprime N' := Nat.Coprime.pow_left k (Nat.coprime_ordCompl hp hN0)
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hN'dvd (ZMod.unitOfCoprime (p ^ k) hcop)
  set A : Finset (AuxGal e →* ℂˣ) :=
    Finset.univ.filter (fun ψ => ¬ p ∣ (chiPsi q d e ψ).conductor) with hA
  -- values of `χ_ψ(p^k)`
  have hzero : ∀ ψ : AuxGal e →* ℂˣ, p ∣ (chiPsi q d e ψ).conductor →
      chiPrimVal q d e ψ (p ^ k) = 0 := by
    intro ψ hdvd
    unfold chiPrimVal
    refine MulChar.map_nonunit _ ?_
    rw [ZMod.isUnit_iff_coprime]
    intro hc
    exact (Nat.Prime.coprime_iff_not_dvd hp).1
      (Nat.Coprime.coprime_dvd_left (dvd_pow_self p (by omega)) hc) hdvd
  have key : ∀ (χ : DirichletCharacter ℂ N) (χ' : DirichletCharacter ℂ N'),
      χ = changeLevel hN'dvd χ' →
      χ.primitiveCharacter ((p ^ k : ℕ) : ZMod χ.conductor) = χ' ((p ^ k : ℕ) : ZMod N') := by
    rintro χ χ' rfl
    have h1 := primitiveCharacter_changeLevel_apply hN'dvd χ' ((p ^ k : ℕ) : ℤ)
    have h2 := primitiveCharacter_apply_of_isCoprime χ' (a := ((p ^ k : ℕ) : ℤ))
      (Nat.Coprime.isCoprime hcop)
    simp only [Int.cast_natCast] at h1 h2
    rw [h1, h2]
  have hval : ∀ ψ ∈ A, chiPrimVal q d e ψ (p ^ k) = ((ψ (coordHom q d e u) : ℂˣ) : ℂ) := by
    intro ψ hψ
    have hnd : ¬ p ∣ (chiPsi q d e ψ).conductor := (Finset.mem_filter.1 hψ).2
    have hcd : (chiPsi q d e ψ).conductor ∣ N' := by
      have h1 : (chiPsi q d e ψ).conductor ∣ p ^ N.factorization p * N' := by
        rw [Nat.ordProj_mul_ordCompl_eq_self]; exact (chiPsi q d e ψ).conductor_dvd_level
      exact (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).symm).dvd_of_dvd_mul_left h1
    have hF : (chiPsi q d e ψ).FactorsThrough N' :=
      (mem_conductorSet_iff_conductor_dvd _ hN'dvd).2 hcd
    have h1 := key (chiPsi q d e ψ) hF.χ₀ hF.eq_changeLevel
    unfold chiPrimVal
    rw [h1, ← ZMod.coe_unitOfCoprime (p ^ k) hcop, ← hu, ZMod.unitsMap_val,
      ← changeLevel_eq_cast_of_dvd _ hN'dvd, ← hF.eq_changeLevel, chiPsi, MulChar.ofUnitHom_coe]
    rfl
  -- `A` is closed under multiplication
  have hmul : ∀ ψ ∈ A, ∀ ψ' ∈ A, ψ * ψ' ∈ A := by
    intro ψ hψ ψ' hψ'
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hdvd => ?_⟩
    rw [chiPsi_mul] at hdvd
    have h1 := hdvd.trans (conductor_mul_dvd_lcm_conductor _ _)
    have h2 := h1.trans (Nat.lcm_dvd_mul _ _)
    rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
    · exact (Finset.mem_filter.1 hψ).2 h3
    · exact (Finset.mem_filter.1 hψ').2 h3
  obtain ⟨c, hc0, hc⟩ := sum_char_nonneg A hmul (coordHom q d e u * g⁻¹)
  have hsum : ∑ ψ : AuxGal e →* ℂˣ, starRingEnd ℂ ((ψ g : ℂˣ) : ℂ) * chiPrimVal q d e ψ (p ^ k) =
      (c : ℂ) := by
    rw [← hc, hA, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    split_ifs with h
    · rw [hzero ψ h, mul_zero]
    · rw [hval ψ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), conj_char, map_mul, Units.val_mul]
      ring
  unfold frobMass
  rw [finsum_eq_sum_of_fintype, hsum, Complex.ofReal_re]
  positivity

/-- `Λ(r) μ_r(g) ≥ 0`. -/
lemma vonMangoldt_mul_frobMass_nonneg (r : ℕ) (g : AuxGal e) :
    0 ≤ ArithmeticFunction.vonMangoldt r * frobMass q d e r g := by
  by_cases h : ArithmeticFunction.vonMangoldt r = 0
  · rw [h, zero_mul]
  · obtain ⟨p, k, hp, hk, rfl⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.1 h
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (frobMass_nonneg q d e (Nat.prime_iff.2 hp) hk g)

end FrobMass

/-! ## The kernel `K_y(g) = F_y(g)/y` -/

section Analytic

variable (q d e : ℕ) [Fact q.Prime] [Fact d.Prime]

/-- `K_y(g) = F_y(g) / y`. -/
def Ker (y : ℝ) (g : AuxGal e) : ℝ := Fy q d e y g / y

/-- `∑_{r ≤ R} Λ(r) μ_r(g) (1/r - 1/y)_+`. -/
def Mtrunc (R : ℕ) (y : ℝ) (g : AuxGal e) : ℝ :=
  ∑ r ∈ Finset.Icc 1 R,
    ArithmeticFunction.vonMangoldt r * frobMass q d e r g * max (1 / (r : ℝ) - 1 / y) 0

lemma psi_Icc_one (t : ℝ) :
    Chebyshev.psi t = ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt k := by
  rw [show (1 : ℕ) = Order.succ 0 from rfl, Finset.Icc_succ_left_eq_Ioc]; rfl

/-- `K_y(g) = ∑_{r ≤ R} Λ(r) μ_r(g) (1/r - 1/y)_+ + c_g - log y / (4n)` for `R ≥ ⌊y⌋`. -/
lemma Ker_eq (hqd : AuxPrimes q d) {y : ℝ} (hy : 0 < y) {R : ℕ} (hR : ⌊y⌋₊ ≤ R) (g : AuxGal e) :
    Ker q d e y g = Mtrunc q d e R y g + cG q d e g - Real.log y / (4 * 2 ^ e) := by
  have hzero : ∀ r ∈ Finset.Icc 1 R, r ∉ Finset.Icc 1 ⌊y⌋₊ →
      ArithmeticFunction.vonMangoldt r * frobMass q d e r g * max (1 / (r : ℝ) - 1 / y) 0 = 0 := by
    intro r hr hr'
    have hr1 := (Finset.mem_Icc.1 hr).1
    have hlt : y < r := by
      by_contra hnot
      push Not at hnot
      exact hr' (Finset.mem_Icc.2 ⟨hr1, (Nat.le_floor_iff hy.le).2 hnot⟩)
    rw [max_eq_right (sub_nonpos.2 (one_div_le_one_div_of_le hy hlt.le)), mul_zero]
  have hM : Mtrunc q d e R y g = ∑ r ∈ Finset.Icc 1 ⌊y⌋₊,
      ArithmeticFunction.vonMangoldt r * frobMass q d e r g * (1 / (r : ℝ) - 1 / y) := by
    unfold Mtrunc
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hR) hzero]
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.1 hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
    have hle : (r : ℝ) ≤ y := (Nat.le_floor_iff hy.le).1 hr2
    rw [max_eq_left (sub_nonneg.2 (one_div_le_one_div_of_le hr0 hle))]
  have hterm : ∀ r ∈ Finset.Icc 1 ⌊y⌋₊,
      ArithmeticFunction.vonMangoldt r * frobMass q d e r g * (y / r - 1) =
      y * (ArithmeticFunction.vonMangoldt r * frobMass q d e r g * (1 / (r : ℝ) - 1 / y)) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (Finset.mem_Icc.1 hr).1
    field_simp
  rw [hM, Ker, Fy_formula, tG_eq q d e hqd, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  field_simp

lemma norm_char (ψ : AuxGal e →* ℂˣ) (g : AuxGal e) : ‖((ψ g : ℂˣ) : ℂ)‖ = 1 := by
  have hpow : ((ψ g : ℂˣ) : ℂ) ^ Fintype.card (AuxGal e) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero

/-- `|F_y(g)| ≤ max_ψ |G_{χ_ψ}(y)|`. -/
lemma abs_Fy_le (he : 1 ≤ e) (y B : ℝ) (g : AuxGal e)
    (hB : ∀ ψ : AuxGal e →* ℂˣ, ‖Gprim (chiPsi q d e ψ) y‖ ≤ B) : |Fy q d e y g| ≤ B := by
  have : Fintype (AuxGal e →* ℂˣ) := Fintype.ofFinite _
  have hcard : ((Finset.univ : Finset (AuxGal e →* ℂˣ)).card : ℝ) = 4 * 2 ^ e := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, Nat.card_eq_fintype_card,
      card_auxGal e he]
    push_cast; rfl
  have h4 : (0 : ℝ) < 4 * 2 ^ e := by positivity
  unfold Fy
  rw [finsum_eq_sum_of_fintype, abs_div, abs_of_pos h4, div_le_iff₀ h4]
  calc |(∑ ψ : AuxGal e →* ℂˣ, starRingEnd ℂ ((ψ g : ℂˣ) : ℂ) * Gprim (chiPsi q d e ψ) y).re|
      ≤ ‖∑ ψ : AuxGal e →* ℂˣ, starRingEnd ℂ ((ψ g : ℂˣ) : ℂ) * Gprim (chiPsi q d e ψ) y‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ∑ ψ : AuxGal e →* ℂˣ, ‖starRingEnd ℂ ((ψ g : ℂˣ) : ℂ) * Gprim (chiPsi q d e ψ) y‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ψ : AuxGal e →* ℂˣ, B := Finset.sum_le_sum fun ψ _ => by
        rw [norm_mul, RCLike.norm_conj, norm_char, one_mul]; exact hB ψ
    _ = B * (4 * 2 ^ e) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring

lemma sum_g_weighted (hqd : AuxPrimes q d) (he : 1 ≤ e) (R : ℕ) (c : ℕ → ℝ) :
    ∑ g : AuxGal e, ∑ r ∈ Finset.Icc 1 R,
        ArithmeticFunction.vonMangoldt r * frobMass q d e r g * c r =
      ∑ r ∈ Finset.Icc 1 R, ArithmeticFunction.vonMangoldt r * c r := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_frobMass q d e hqd he, mul_one]

lemma card_auxGal_real (he : 1 ≤ e) :
    ((Finset.univ : Finset (AuxGal e)).card : ℝ) = 4 * 2 ^ e := by
  rw [Finset.card_univ, card_auxGal e he]; push_cast; rfl

/-- The variation bound `‖K_x‖₁ ≤ (4n + 1) ω + (log 4 + 4) + 2 log Z`
(`eq:weight-variation`), from the bound `|G_{χ_ψ}(Z)| ≤ Z ω`. -/
lemma sum_abs_Ker_le (hqd : AuxPrimes q d) (he : 1 ≤ e) {x Z ω : ℝ} (hx : 1 ≤ x) (hxZ : x ≤ Z)
    (hthin : ∀ ψ : AuxGal e →* ℂˣ, ‖Gprim (chiPsi q d e ψ) Z‖ ≤ Z * ω) :
    ∑ g : AuxGal e, |Ker q d e x g| ≤
      (4 * 2 ^ e + 1) * ω + (Real.log 4 + 4) + 2 * Real.log Z := by
  have hx0 : 0 < x := by linarith
  have hZ0 : 0 < Z := by linarith
  have h4 : (0 : ℝ) < 4 * 2 ^ e := by positivity
  set R := ⌊Z⌋₊ with hR
  have hRx : ⌊x⌋₊ ≤ R := Nat.floor_le_floor hxZ
  have hlogc : 0 ≤ (Real.log Z - Real.log x) / (4 * 2 ^ e) :=
    div_nonneg (sub_nonneg.2 (Real.log_le_log hx0 hxZ)) h4.le
  have hpt : ∀ g : AuxGal e, |Ker q d e x g| ≤
      ω + (∑ r ∈ Finset.Icc 1 R,
        ArithmeticFunction.vonMangoldt r * frobMass q d e r g * (1 / (r : ℝ))) +
      (Real.log Z - Real.log x) / (4 * 2 ^ e) := by
    intro g
    have hKZ : |Ker q d e Z g| ≤ ω := by
      unfold Ker
      rw [abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0, mul_comm]
      exact abs_Fy_le q d e he Z (Z * ω) g hthin
    have e1 := Ker_eq q d e hqd hx0 hRx g
    have e2 := Ker_eq q d e hqd hZ0 (le_refl R) g
    have hM0 : 0 ≤ Mtrunc q d e R Z g - Mtrunc q d e R x g := by
      unfold Mtrunc
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun r _ => ?_
      rw [← mul_sub]
      refine mul_nonneg (vonMangoldt_mul_frobMass_nonneg q d e r g) ?_
      rw [sub_nonneg]
      exact max_le_max (sub_le_sub_left (one_div_le_one_div_of_le hx0 hxZ) _) le_rfl
    have hM1 : Mtrunc q d e R Z g - Mtrunc q d e R x g ≤ ∑ r ∈ Finset.Icc 1 R,
        ArithmeticFunction.vonMangoldt r * frobMass q d e r g * (1 / (r : ℝ)) := by
      unfold Mtrunc
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (vonMangoldt_mul_frobMass_nonneg q d e r g)
      have h0 : (0 : ℝ) ≤ 1 / Z := by positivity
      have h1 : max (1 / (r : ℝ) - 1 / Z) 0 ≤ 1 / (r : ℝ) :=
        max_le (by linarith) (by positivity)
      have h2 : 0 ≤ max (1 / (r : ℝ) - 1 / x) 0 := le_max_right _ _
      linarith
    have hKZ' := abs_le.1 hKZ
    have hdiv : (Real.log Z - Real.log x) / (4 * 2 ^ e) =
        Real.log Z / (4 * 2 ^ e) - Real.log x / (4 * 2 ^ e) := sub_div _ _ _
    rw [abs_le]
    constructor <;> linarith
  -- `∑_{r ≤ Z} Λ(r)/r ≤ ω + (log 4 + 4) + log Z`, from `G(Z)`
  have hL : ∑ r ∈ Finset.Icc 1 R, ArithmeticFunction.vonMangoldt r * (1 / (r : ℝ)) ≤
      ω + (Real.log 4 + 4) + Real.log Z := by
    have hG : |G Z| ≤ Z * ω := by
      have := hthin 1
      rwa [chiPsi_one, Gprim_one, Complex.norm_real, Real.norm_eq_abs] at this
    have hpsi : ∑ r ∈ Finset.Icc 1 R, ArithmeticFunction.vonMangoldt r ≤ (Real.log 4 + 4) * Z := by
      rw [← psi_Icc_one]; exact Chebyshev.psi_le_const_mul_self hZ0.le
    have hGdef : G Z = (∑ n ∈ Finset.Icc 1 R, ArithmeticFunction.vonMangoldt n * (Z / (n : ℝ) - 1))
        - Z * Real.log Z + (1 + Real.eulerMascheroniConstant) * Z := rfl
    have hsplit : ∑ n ∈ Finset.Icc 1 R, ArithmeticFunction.vonMangoldt n * (Z / (n : ℝ) - 1) =
        Z * (∑ r ∈ Finset.Icc 1 R, ArithmeticFunction.vonMangoldt r * (1 / (r : ℝ))) -
          ∑ r ∈ Finset.Icc 1 R, ArithmeticFunction.vonMangoldt r := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    have hγ : 0 < Real.eulerMascheroniConstant := by
      have := Real.one_half_lt_eulerMascheroniConstant; linarith
    have hGle := (abs_le.1 hG).2
    have hmain : Z * (∑ r ∈ Finset.Icc 1 R, ArithmeticFunction.vonMangoldt r * (1 / (r : ℝ))) ≤
        Z * (ω + (Real.log 4 + 4) + Real.log Z) := by
      nlinarith
    exact le_of_mul_le_mul_left hmain hZ0
  calc ∑ g : AuxGal e, |Ker q d e x g|
      ≤ ∑ g : AuxGal e, (ω + (∑ r ∈ Finset.Icc 1 R,
          ArithmeticFunction.vonMangoldt r * frobMass q d e r g * (1 / (r : ℝ))) +
          (Real.log Z - Real.log x) / (4 * 2 ^ e)) := Finset.sum_le_sum fun g _ => hpt g
    _ = 4 * 2 ^ e * ω + (∑ r ∈ Finset.Icc 1 R, ArithmeticFunction.vonMangoldt r * (1 / (r : ℝ))) +
          (Real.log Z - Real.log x) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_g_weighted q d e hqd he,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_auxGal_real e he]
        field_simp
    _ ≤ (4 * 2 ^ e + 1) * ω + (Real.log 4 + 4) + 2 * Real.log Z := by
        have := Real.log_nonneg hx
        linarith

/-- The local bound near `x`: if `|y_g - x| ≤ 2/x` for every `g`, then
`∑_g |K_{y_g}(g) - K_x(g)| ≤ (4 + 8 (log 4 + 4)) / x²`. -/
lemma sum_abs_Ker_sub_le (hqd : AuxPrimes q d) (he : 1 ≤ e) {x : ℝ} (hx : 2 ≤ x)
    (y : AuxGal e → ℝ) (hy : ∀ g, |y g - x| ≤ 2 / x) :
    ∑ g : AuxGal e, |Ker q d e (y g) g - Ker q d e x g| ≤
      (4 + 8 * (Real.log 4 + 4)) / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have h4 : (0 : ℝ) < 4 * 2 ^ e := by positivity
  set R := ⌊x⌋₊ + 1 with hR
  have h2x : 2 / x ≤ 1 := by rw [div_le_one hx0]; exact hx
  have hyb : ∀ g, x - 1 ≤ y g ∧ y g ≤ x + 1 := fun g => by
    have := abs_le.1 (hy g); constructor <;> linarith
  have hy0 : ∀ g, 0 < y g := fun g => by linarith [(hyb g).1]
  have hyhalf : ∀ g, x ≤ 2 * y g := fun g => by linarith [(hyb g).1]
  have hRy : ∀ g, ⌊y g⌋₊ ≤ R := fun g => by
    have := Nat.floor_le_floor (hyb g).2
    rwa [Nat.floor_add_one hx0.le] at this
  have hRx : ⌊x⌋₊ ≤ R := Nat.le_succ _
  have hd1 : ∀ g, (x - y g) * x ≤ 2 := fun g => by
    have := (abs_le.1 (hy g)).1
    rw [← le_div_iff₀ hx0]; linarith
  have hd2 : ∀ g, (y g - x) * x ≤ 2 := fun g => by
    have := (abs_le.1 (hy g)).2
    rw [← le_div_iff₀ hx0]; linarith
  have hinv : ∀ g, |1 / y g - 1 / x| ≤ 4 / x ^ 3 := by
    intro g
    have e1 : 1 / y g - 1 / x = (x - y g) / (x * y g) := by
      have := (hy0 g).ne'; field_simp
    have hxy : 0 < x * y g := mul_pos hx0 (hy0 g)
    rw [e1, abs_div, abs_of_pos hxy, div_le_div_iff₀ hxy (by positivity)]
    have h3 := hyhalf g
    have hxx : 0 < x * x := mul_pos hx0 hx0
    have hab : |x - y g| * x ≤ 2 := by
      rw [abs_sub_comm, ← le_div_iff₀ hx0]; exact hy g
    nlinarith [mul_le_mul_of_nonneg_right hab hxx.le, mul_le_mul_of_nonneg_left h3 hx0.le]
  have hlog : ∀ g, |Real.log (y g) - Real.log x| ≤ 4 / x ^ 2 := by
    intro g
    have hyp := hy0 g
    have h1 : Real.log (y g) - Real.log x ≤ (y g - x) / x := by
      have := Real.log_le_sub_one_of_pos (div_pos hyp hx0)
      rw [Real.log_div hyp.ne' hx0.ne'] at this
      calc Real.log (y g) - Real.log x ≤ y g / x - 1 := this
        _ = (y g - x) / x := by field_simp
    have h2 : Real.log x - Real.log (y g) ≤ (x - y g) / y g := by
      have := Real.log_le_sub_one_of_pos (div_pos hx0 hyp)
      rw [Real.log_div hx0.ne' hyp.ne'] at this
      calc Real.log x - Real.log (y g) ≤ x / y g - 1 := this
        _ = (x - y g) / y g := by field_simp
    have h3 : (y g - x) / x ≤ 4 / x ^ 2 := by
      rw [div_le_div_iff₀ hx0 (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (hd2 g) hx0.le]
    have h4' : (x - y g) / y g ≤ 4 / x ^ 2 := by
      rw [div_le_div_iff₀ hyp (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (hd1 g) hx0.le, hyhalf g]
    rw [abs_le]
    constructor <;> linarith
  have hpt : ∀ g : AuxGal e, |Ker q d e (y g) g - Ker q d e x g| ≤
      (∑ r ∈ Finset.Icc 1 R,
        ArithmeticFunction.vonMangoldt r * frobMass q d e r g * (4 / x ^ 3)) +
      4 / x ^ 2 / (4 * 2 ^ e) := by
    intro g
    have e1 := Ker_eq q d e hqd (hy0 g) (hRy g) g
    have e2 := Ker_eq q d e hqd hx0 hRx g
    have hM : |Mtrunc q d e R (y g) g - Mtrunc q d e R x g| ≤ ∑ r ∈ Finset.Icc 1 R,
        ArithmeticFunction.vonMangoldt r * frobMass q d e r g * (4 / x ^ 3) := by
      unfold Mtrunc
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (vonMangoldt_mul_frobMass_nonneg q d e r g)]
      refine mul_le_mul_of_nonneg_left ?_ (vonMangoldt_mul_frobMass_nonneg q d e r g)
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      have : 1 / (r : ℝ) - 1 / y g - (1 / (r : ℝ) - 1 / x) = -(1 / y g - 1 / x) := by ring
      rw [this, abs_neg]
      exact hinv g
    have hL : |(Real.log (y g) - Real.log x) / (4 * 2 ^ e)| ≤ 4 / x ^ 2 / (4 * 2 ^ e) := by
      rw [abs_div, abs_of_pos h4]
      exact div_le_div_of_nonneg_right (hlog g) h4.le
    have hdiff : Ker q d e (y g) g - Ker q d e x g =
        (Mtrunc q d e R (y g) g - Mtrunc q d e R x g) -
          (Real.log (y g) - Real.log x) / (4 * 2 ^ e) := by
      rw [e1, e2]; ring
    rw [hdiff]
    exact (abs_sub _ _).trans (add_le_add hM hL)
  have hpsi : ∑ r ∈ Finset.Icc 1 R, ArithmeticFunction.vonMangoldt r ≤ (Real.log 4 + 4) * (2 * x) := by
    have h1 : ∑ r ∈ Finset.Icc 1 R, ArithmeticFunction.vonMangoldt r = Chebyshev.psi (R : ℝ) := by
      rw [psi_Icc_one, Nat.floor_natCast]
    have hRle : (R : ℝ) ≤ 2 * x := by
      rw [hR]; push_cast
      have := Nat.floor_le hx0.le
      linarith
    rw [h1]
    refine (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg R)).trans ?_
    exact mul_le_mul_of_nonneg_left hRle (by positivity)
  calc ∑ g : AuxGal e, |Ker q d e (y g) g - Ker q d e x g|
      ≤ ∑ g : AuxGal e, ((∑ r ∈ Finset.Icc 1 R,
          ArithmeticFunction.vonMangoldt r * frobMass q d e r g * (4 / x ^ 3)) +
          4 / x ^ 2 / (4 * 2 ^ e)) := Finset.sum_le_sum fun g _ => hpt g
    _ = (∑ r ∈ Finset.Icc 1 R, ArithmeticFunction.vonMangoldt r) * (4 / x ^ 3) + 4 / x ^ 2 := by
        rw [Finset.sum_add_distrib, sum_g_weighted q d e hqd he, Finset.sum_const, nsmul_eq_mul,
          card_auxGal_real e he, ← Finset.sum_mul]
        field_simp
    _ ≤ (Real.log 4 + 4) * (2 * x) * (4 / x ^ 3) + 4 / x ^ 2 := by
        have : (0 : ℝ) ≤ 4 / x ^ 3 := by positivity
        linarith [mul_le_mul_of_nonneg_right hpsi this]
    _ = (4 + 8 * (Real.log 4 + 4)) / x ^ 2 := by field_simp; ring

end Analytic

/-! ## Assembly of `prop:one-shift` -/

section Assembly

variable (q d e : ℕ) [Fact q.Prime] [Fact d.Prime]

/-- The node `p_t (1, k)` is thick exactly when `k = (0, h)` and `h + t ∈ T₂ + u₀`. -/
lemma isThick_iff {e : ℕ} (T₂ : Finset (AuxH e)) (u₀ t : AuxH e) (i : Multiplicative (ZMod 2))
    (h : AuxH e) :
    IsThick T₂ u₀ ((1, (i, h) * (Multiplicative.ofAdd 1, t)) : AuxGal e) ↔
      i = 1 ∧ h * t * u₀⁻¹ ∈ T₂ := by
  unfold IsThick
  rcases two_cases i with rfl | rfl
  · simp
  · simp [ofAdd_one_mul_self, ofAdd_one_ne_one.symm]

/-- The bound for one pair `(j, t)`: thin places, the comparison at thick places and the
replacement of `a_t` by `b x`. -/
lemma pair_bound (hqd : AuxPrimes q d) (he : 1 ≤ e) {ε x ω : ℝ} (hx : 2 ≤ x)
    (hxZ : x ≤ Real.exp (x ^ (ε / 3))) {m : ℕ}
    (T₂ T : Finset (AuxH e)) (u₀ : AuxH e) (a : AuxH e → ℝ) (w : Fin m → AuxGal e → ℝ)
    (hWR : WeightRanges ε x T₂ T u₀ a w)
    (hthin : ∀ ψ : AuxGal e →* ℂˣ, ∀ y : ℝ, Real.exp (x ^ (ε / 3)) / 3 ≤ y →
      ‖Gprim (chiPsi q d e ψ) y‖ / y ≤ ω)
    (j : Fin m) (t : AuxH e) (ht : t ∈ T) :
    |a t * (∑ k : Multiplicative (ZMod 2) × AuxH e,
        Ker q d e (a t / w j ((1, k * (Multiplicative.ofAdd 1, t)) : AuxGal e))
          (Multiplicative.ofAdd 1, k)) -
      Real.exp (x ^ ε) * x * ∑ h : AuxH e,
        (if h * t * u₀⁻¹ ∈ T₂ then Ker q d e x (Multiplicative.ofAdd 1, 1, h) else 0)| ≤
    Real.exp (x ^ ε) * (4 * 2 ^ e * x * ω + 2 * x * ((4 + 8 * (Real.log 4 + 4)) / x ^ 2) +
      ((4 * 2 ^ e + 1) * ω + (Real.log 4 + 4) + 2 * Real.log (Real.exp (x ^ (ε / 3)))) / x) := by
  obtain ⟨hA, hW⟩ := hWR
  set b := Real.exp (x ^ ε) with hb
  set Z := Real.exp (x ^ (ε / 3)) with hZ
  have hx0 : 0 < x := by linarith
  have hb0 : 0 < b := Real.exp_pos _
  have hZ0 : 0 < Z := Real.exp_pos _
  have hxx : 4 ≤ x * x := by nlinarith
  have hinvx : 1 / x ≤ x / 4 := by rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
  -- the weight `a_t`
  have hat := abs_le.1 (hA t ht)
  rw [inv_eq_one_div] at hat
  have ha_lo : b * (x - 1 / x) ≤ a t := by
    calc b * (x - 1 / x) ≤ b * (a t / b) :=
          mul_le_mul_of_nonneg_left (by linarith [hat.1]) hb0.le
      _ = a t := by field_simp
  have ha_hi : a t ≤ b * (x + 1 / x) := by
    calc a t = b * (a t / b) := by field_simp
      _ ≤ b * (x + 1 / x) := mul_le_mul_of_nonneg_left (by linarith [hat.2]) hb0.le
  have ha0 : 0 < a t := lt_of_lt_of_le (mul_pos hb0 (by linarith)) ha_lo
  have ha2 : a t ≤ 2 * (b * x) := by nlinarith
  have habx : |a t - b * x| ≤ b / x := by
    rw [abs_le]; constructor
    · have : b * (x - 1 / x) = b * x - b / x := by ring
      linarith
    · have : b * (x + 1 / x) = b * x + b / x := by ring
      linarith
  have hr2 : x ^ (-2 : ℝ) = 1 / x ^ 2 := by
    rw [Real.rpow_neg hx0.le, Real.rpow_two, one_div]
  -- nodes
  set ρ : Multiplicative (ZMod 2) × AuxH e → AuxGal e :=
    fun k => (1, k * (Multiplicative.ofAdd 1, t)) with hρ
  set gk : Multiplicative (ZMod 2) × AuxH e → AuxGal e :=
    fun k => (Multiplicative.ofAdd 1, k) with hgk
  set yk : Multiplicative (ZMod 2) × AuxH e → ℝ := fun k => a t / w j (ρ k) with hyk
  have hwpos : ∀ k, 0 < w j (ρ k) := fun k => (hW j (ρ k) rfl).1
  have hyk0 : ∀ k, 0 < yk k := fun k => div_pos ha0 (hwpos k)
  -- thin places
  have hthinK : ∀ k, ¬ IsThick T₂ u₀ (ρ k) → |Ker q d e (yk k) (gk k)| ≤ ω := by
    intro k hk
    have hwk := (hW j (ρ k) rfl).2.2 hk
    have hZy : Z / 3 ≤ yk k := by
      rw [hyk, le_div_iff₀ (hwpos k)]
      have h1 : Z * w j (ρ k) ≤ 2 * x * b := by
        have := mul_le_mul_of_nonneg_left hwk hZ0.le
        rwa [mul_div_cancel₀ _ hZ0.ne'] at this
      have h2 : 2 * x * b / 3 ≤ b * (x - 1 / x) := by
        have : 2 * x / 3 ≤ x - 1 / x := by linarith
        nlinarith
      linarith
    unfold Ker
    rw [abs_div, abs_of_pos (hyk0 k), div_le_iff₀ (hyk0 k)]
    refine abs_Fy_le q d e he _ _ _ fun ψ => ?_
    have := hthin ψ (yk k) hZy
    rw [div_le_iff₀ (hyk0 k)] at this
    linarith
  -- thick places
  have hthickK : ∀ k, IsThick T₂ u₀ (ρ k) → |yk k - x| ≤ 2 / x := by
    intro k hk
    obtain ⟨hw1, hw2⟩ := (hW j (ρ k) rfl).2.1 hk
    rw [hr2] at hw2
    have hup : yk k ≤ x + 1 / x := by
      rw [hyk, div_le_iff₀ (hwpos k)]
      nlinarith
    have hlo : x - 2 / x ≤ yk k := by
      rw [hyk, le_div_iff₀ (hwpos k)]
      have h1 : (x - 2 / x) * w j (ρ k) ≤ (x - 2 / x) * (b * (1 + 1 / x ^ 2)) :=
        mul_le_mul_of_nonneg_left hw2 (by
          have : 2 / x ≤ 1 := by rw [div_le_one hx0]; exact hx
          linarith)
      have h2 : (x - 2 / x) * (b * (1 + 1 / x ^ 2)) ≤ b * (x - 1 / x) := by
        have e : (x - 2 / x) * (b * (1 + 1 / x ^ 2)) = b * (x - 1 / x - 2 / x ^ 3) := by
          field_simp; ring
        rw [e]
        have : (0 : ℝ) ≤ 2 / x ^ 3 := by positivity
        nlinarith
      linarith
    rw [abs_le]; constructor
    · linarith
    · have : 1 / x ≤ 2 / x := by rw [div_le_div_iff₀ hx0 hx0]; nlinarith
      linarith
  have hω0 : 0 ≤ ω := le_trans (div_nonneg (norm_nonneg _) hZ0.le) (hthin 1 Z (by linarith))
  have hthinZ : ∀ ψ : AuxGal e →* ℂˣ, ‖Gprim (chiPsi q d e ψ) Z‖ ≤ Z * ω := fun ψ => by
    have := hthin ψ Z (by linarith)
    rwa [div_le_iff₀ hZ0, mul_comm] at this
  have hVar := sum_abs_Ker_le q d e hqd he (by linarith : (1 : ℝ) ≤ x) hxZ hthinZ
  set V := (4 * 2 ^ e + 1) * ω + (Real.log 4 + 4) + 2 * Real.log Z with hV
  set c₂ := (4 + 8 * (Real.log 4 + 4)) with hc₂
  set P : Multiplicative (ZMod 2) × AuxH e → Prop := fun k => IsThick T₂ u₀ (ρ k) with hP
  set S1 := ∑ k : Multiplicative (ZMod 2) × AuxH e, (if P k then Ker q d e x (gk k) else 0)
    with hS1def
  set S2 := ∑ k : Multiplicative (ZMod 2) × AuxH e,
    (if P k then Ker q d e (yk k) (gk k) - Ker q d e x (gk k) else 0) with hS2def
  set S3 := ∑ k : Multiplicative (ZMod 2) × AuxH e,
    (if P k then 0 else Ker q d e (yk k) (gk k)) with hS3def
  have hsplit : ∑ k : Multiplicative (ZMod 2) × AuxH e, Ker q d e (yk k) (gk k) =
      S1 + S2 + S3 := by
    rw [hS1def, hS2def, hS3def, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have hS1 : S1 = ∑ h : AuxH e,
      (if h * t * u₀⁻¹ ∈ T₂ then Ker q d e x (Multiplicative.ofAdd 1, 1, h) else 0) := by
    rw [hS1def, Fintype.sum_prod_type, sum_mulZ2]
    simp only [hP, hρ, hgk, isThick_iff]
    simp
  have hS1V : |S1| ≤ V := by
    refine le_trans ?_ hVar
    rw [hS1def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : Multiplicative (ZMod 2) × AuxH e, |if P k then Ker q d e x (gk k) else 0|
        ≤ ∑ k : Multiplicative (ZMod 2) × AuxH e, |Ker q d e x (gk k)| :=
          Finset.sum_le_sum fun k _ => by split_ifs <;> simp
      _ ≤ ∑ g : AuxGal e, |Ker q d e x g| := by
          rw [Fintype.sum_prod_type (f := fun g : AuxGal e => |Ker q d e x g|), sum_mulZ2]
          have : 0 ≤ ∑ k : Multiplicative (ZMod 2) × AuxH e,
              |Ker q d e x ((1, k) : AuxGal e)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          linarith
  have hS2 : |S2| ≤ c₂ / x ^ 2 := by
    set yh : AuxGal e → ℝ :=
      fun g => if g.1 = Multiplicative.ofAdd 1 ∧ P g.2 then yk g.2 else x with hyh
    have hyh' : ∀ g, |yh g - x| ≤ 2 / x := by
      intro g
      simp only [hyh]
      split_ifs with h
      · exact hthickK _ h.2
      · simp only [sub_self, abs_zero]; positivity
    refine le_trans ?_ (sum_abs_Ker_sub_le q d e hqd he hx yh hyh')
    rw [hS2def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fintype.sum_prod_type (f := fun g : AuxGal e => |Ker q d e (yh g) g - Ker q d e x g|),
      sum_mulZ2]
    have h1 : ∑ k : Multiplicative (ZMod 2) × AuxH e,
        |Ker q d e (yh ((1, k) : AuxGal e)) (1, k) - Ker q d e x (1, k)| = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [hyh, ofAdd_one_ne_one.symm]
    rw [h1, zero_add]
    refine Finset.sum_le_sum fun k _ => le_of_eq ?_
    by_cases hk : P k <;> simp [hyh, hgk, hk]
  have hS3 : |S3| ≤ 2 * 2 ^ e * ω := by
    rw [hS3def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : Multiplicative (ZMod 2) × AuxH e, |if P k then 0 else Ker q d e (yk k) (gk k)|
        ≤ ∑ _k : Multiplicative (ZMod 2) × AuxH e, ω := Finset.sum_le_sum fun k _ => by
          split_ifs with hk
          · simpa using hω0
          · exact hthinK k hk
      _ = 2 * 2 ^ e * ω := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_half e he]
          push_cast; ring
  rw [hsplit, ← hS1]
  have e1 : a t * (S1 + S2 + S3) - b * x * S1 = (a t - b * x) * S1 + a t * S2 + a t * S3 := by
    ring
  rw [e1]
  have hbx : 0 < b * x := mul_pos hb0 hx0
  calc |(a t - b * x) * S1 + a t * S2 + a t * S3|
      ≤ |(a t - b * x) * S1| + |a t * S2| + |a t * S3| := abs_add_three _ _ _
    _ ≤ b / x * V + 2 * (b * x) * (c₂ / x ^ 2) + 2 * (b * x) * (2 * 2 ^ e * ω) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos ha0]
        have hV0 : 0 ≤ V := (abs_nonneg _).trans hS1V
        have hc0 : 0 ≤ c₂ / x ^ 2 := (abs_nonneg _).trans hS2
        have hbx' : 0 ≤ b / x := by positivity
        have t1 : |a t - b * x| * |S1| ≤ b / x * V := mul_le_mul habx hS1V (abs_nonneg _) hbx'
        have t2 : a t * |S2| ≤ 2 * (b * x) * (c₂ / x ^ 2) := mul_le_mul ha2 hS2 (abs_nonneg _) (by positivity)
        have t3 : a t * |S3| ≤ 2 * (b * x) * (2 * 2 ^ e * ω) := mul_le_mul ha2 hS3 (abs_nonneg _) (by positivity)
        linarith
    _ = b * (4 * 2 ^ e * x * ω + 2 * x * (c₂ / x ^ 2) + V / x) := by field_simp; ring

/-- The deterministic form of `eq:one-shift`: the error is at most
`κ₄ · 4 x V + 4 E₀ / δ₂`, where `κ₄` bounds `|C_s / (N_T δ₂) - 1|`, `V` is the variation bound
and `E₀` is the error for one pair `(j, t)`. -/
lemma one_shift_bound (hqd : AuxPrimes q d) (he : 1 ≤ e) {ε x ω κ₄ : ℝ} (hx : 2 ≤ x)
    (hxZ : x ≤ Real.exp (x ^ (ε / 3))) {m : ℕ} (hm : 1 ≤ m)
    (T₂ T : Finset (AuxH e)) (hT₂ : 0 < T₂.card) (hT : 0 < T.card) (u₀ : AuxH e)
    (a : AuxH e → ℝ) (w : Fin m → AuxGal e → ℝ) (hWR : WeightRanges ε x T₂ T u₀ a w)
    (hthin : ∀ ψ : AuxGal e →* ℂˣ, ∀ y : ℝ, Real.exp (x ^ (ε / 3)) / 3 ≤ y →
      ‖Gprim (chiPsi q d e ψ) y‖ / y ≤ ω)
    (hC : ∀ s : AuxH e,
      |(transCount T₂ T s : ℝ) / (T.card * ((T₂.card : ℝ) / 2 ^ e)) - 1| ≤ κ₄) :
    |excess q d e T a w / Qnorm ε x m T₂ T -
        4 * ∑ h : AuxH e, Fy q d e x (Multiplicative.ofAdd 1, 1, h)| ≤
      κ₄ * (4 * x * ((4 * 2 ^ e + 1) * ω + (Real.log 4 + 4) +
        2 * Real.log (Real.exp (x ^ (ε / 3))))) +
      4 * (4 * 2 ^ e * x * ω + 2 * x * ((4 + 8 * (Real.log 4 + 4)) / x ^ 2) +
        ((4 * 2 ^ e + 1) * ω + (Real.log 4 + 4) + 2 * Real.log (Real.exp (x ^ (ε / 3)))) / x) /
        ((T₂.card : ℝ) / 2 ^ e) := by
  have hx0 : 0 < x := by linarith
  set b := Real.exp (x ^ ε) with hb
  set Z := Real.exp (x ^ (ε / 3)) with hZ
  have hb0 : 0 < b := Real.exp_pos _
  have hZ0 : 0 < Z := Real.exp_pos _
  set V := (4 * 2 ^ e + 1) * ω + (Real.log 4 + 4) + 2 * Real.log Z with hV
  set E₀ := 4 * 2 ^ e * x * ω + 2 * x * ((4 + 8 * (Real.log 4 + 4)) / x ^ 2) + V / x with hE₀
  set δ₂ : ℝ := (T₂.card : ℝ) / 2 ^ e with hδ₂
  have hN₂ : (0 : ℝ) < T₂.card := by exact_mod_cast hT₂
  have hNT : (0 : ℝ) < T.card := by exact_mod_cast hT
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ0 : 0 < δ₂ := by positivity
  have hQ : Qnorm ε x m T₂ T = T.card * m * b * δ₂ / 2 := rfl
  have hQ0 : 0 < Qnorm ε x m T₂ T := by rw [hQ]; positivity
  -- positivity of weights and nodes
  have ha : ∀ t ∈ T, 0 < a t := by
    intro t ht
    have h1 := (abs_le.1 (hWR.1 t ht)).1
    rw [inv_eq_one_div] at h1
    have h2 : 1 / x ≤ 1 := by rw [div_le_one hx0]; linarith
    have h3 : 0 < a t / b := by linarith
    have := mul_pos h3 hb0
    rwa [div_mul_cancel₀ _ hb0.ne'] at this
  have hw : ∀ j : Fin m, ∀ ρ : AuxGal e, InPhi ρ → 0 < w j ρ := fun j ρ hρ => (hWR.2 j ρ hρ).1
  -- the excess as a sum of the pair terms
  set Pjt : Fin m → AuxH e → ℝ := fun j t =>
    a t * ∑ k : Multiplicative (ZMod 2) × AuxH e,
      Ker q d e (a t / w j ((1, k * (Multiplicative.ofAdd 1, t)) : AuxGal e))
        (Multiplicative.ofAdd 1, k) with hPjt
  set K : AuxH e → ℝ := fun h => Ker q d e x (Multiplicative.ofAdd 1, 1, h) with hK
  set Mt : AuxH e → ℝ := fun t =>
    b * x * ∑ h : AuxH e, (if h * t * u₀⁻¹ ∈ T₂ then K h else 0) with hMt
  have hD : excess q d e T a w = 2 * ∑ j : Fin m, ∑ t ∈ T, Pjt j t := by
    rw [excess_eq q d e hqd he T a w ha hw]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    rw [sum_notPhi]
    have hpT : ∀ k : Multiplicative (ZMod 2) × AuxH e,
        pT t ((Multiplicative.ofAdd 1, k) : AuxGal e) = (1, k * (Multiplicative.ofAdd 1, t)) := by
      intro k
      simp [pT, ofAdd_one_mul_self]
    simp only [hpT, hPjt, Ker]
  have hpair : ∀ j : Fin m, ∀ t ∈ T, |Pjt j t - Mt t| ≤ b * E₀ := fun j t ht =>
    pair_bound q d e hqd he hx hxZ T₂ T u₀ a w hWR hthin j t ht
  -- the main term in terms of the translate counts
  set Cc : AuxH e → ℝ := fun h => (transCount T₂ T (u₀ * h⁻¹) : ℝ) with hCc
  have hMsum : ∑ t ∈ T, Mt t = b * x * ∑ h : AuxH e, Cc h * K h := by
    simp only [hMt]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hCc]
    congr 2
    unfold transCount
    congr 1
    refine Finset.filter_congr fun t _ => ?_
    rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_comm t h]
  have hVar : ∑ h : AuxH e, |K h| ≤ V := by
    have hω0 : 0 ≤ ω := le_trans (div_nonneg (norm_nonneg _) hZ0.le) (hthin 1 Z (by linarith))
    have hthinZ : ∀ ψ : AuxGal e →* ℂˣ, ‖Gprim (chiPsi q d e ψ) Z‖ ≤ Z * ω := fun ψ => by
      have := hthin ψ Z (by linarith)
      rwa [div_le_iff₀ hZ0, mul_comm] at this
    refine le_trans ?_ (sum_abs_Ker_le q d e hqd he (by linarith : (1 : ℝ) ≤ x) hxZ hthinZ)
    rw [Fintype.sum_prod_type (f := fun g : AuxGal e => |Ker q d e x g|), sum_mulZ2,
      Fintype.sum_prod_type (f := fun k : Multiplicative (ZMod 2) × AuxH e =>
        |Ker q d e x ((Multiplicative.ofAdd 1, k) : AuxGal e)|), sum_mulZ2]
    have h1 : 0 ≤ ∑ k : Multiplicative (ZMod 2) × AuxH e, |Ker q d e x ((1, k) : AuxGal e)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ h : AuxH e,
        |Ker q d e x ((Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, h) : AuxGal e)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hFK : ∀ h : AuxH e, Fy q d e x (Multiplicative.ofAdd 1, 1, h) = x * K h := fun h => by
    simp only [hK, Ker]; field_simp
  -- decomposition of the error
  have hdecomp : excess q d e T a w / Qnorm ε x m T₂ T -
      4 * ∑ h : AuxH e, Fy q d e x (Multiplicative.ofAdd 1, 1, h) =
      2 * (∑ j : Fin m, ∑ t ∈ T, (Pjt j t - Mt t)) / Qnorm ε x m T₂ T +
      4 * x * ∑ h : AuxH e, (Cc h / (T.card * δ₂) - 1) * K h := by
    have h1 : ∑ j : Fin m, ∑ t ∈ T, (Pjt j t - Mt t) =
        (∑ j : Fin m, ∑ t ∈ T, Pjt j t) - m * (b * x * ∑ h : AuxH e, Cc h * K h) := by
      simp only [Finset.sum_sub_distrib, hMsum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have h2 : ∑ h : AuxH e, (Cc h / (T.card * δ₂) - 1) * K h =
        (∑ h : AuxH e, Cc h * K h) / (T.card * δ₂) - ∑ h : AuxH e, K h := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun h _ => by ring
    rw [hD, h1, h2, hQ]
    simp only [hFK]
    rw [← Finset.mul_sum]
    field_simp
    ring
  rw [hdecomp]
  have hfirst : |2 * (∑ j : Fin m, ∑ t ∈ T, (Pjt j t - Mt t)) / Qnorm ε x m T₂ T| ≤
      4 * E₀ / δ₂ := by
    have hsum : |∑ j : Fin m, ∑ t ∈ T, (Pjt j t - Mt t)| ≤ m * (T.card * (b * E₀)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin m, |∑ t ∈ T, (Pjt j t - Mt t)|
          ≤ ∑ _j : Fin m, (T.card * (b * E₀)) := Finset.sum_le_sum fun j _ => by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ t ∈ T, |Pjt j t - Mt t| ≤ ∑ _t ∈ T, b * E₀ :=
                  Finset.sum_le_sum fun t ht => hpair j t ht
              _ = T.card * (b * E₀) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = m * (T.card * (b * E₀)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [abs_div, abs_mul, abs_of_pos hQ0, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      div_le_div_iff₀ hQ0 hδ0, hQ]
    calc 2 * |∑ j : Fin m, ∑ t ∈ T, (Pjt j t - Mt t)| * δ₂
        ≤ 2 * (m * (T.card * (b * E₀))) * δ₂ := by
          have := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)
          exact mul_le_mul_of_nonneg_right this hδ0.le
      _ = 4 * E₀ * (T.card * m * b * δ₂ / 2) := by ring
  have hsecond : |4 * x * ∑ h : AuxH e, (Cc h / (T.card * δ₂) - 1) * K h| ≤ κ₄ * (4 * x * V) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * x)]
    have h1 : |∑ h : AuxH e, (Cc h / (T.card * δ₂) - 1) * K h| ≤ κ₄ * V := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ h : AuxH e, |(Cc h / (T.card * δ₂) - 1) * K h|
          ≤ ∑ h : AuxH e, κ₄ * |K h| := Finset.sum_le_sum fun h _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hC (u₀ * h⁻¹)) (abs_nonneg _)
        _ = κ₄ * ∑ h : AuxH e, |K h| := by rw [Finset.mul_sum]
        _ ≤ κ₄ * V := mul_le_mul_of_nonneg_left hVar ((abs_nonneg _).trans (hC 1))
    calc 4 * x * |∑ h : AuxH e, (Cc h / (T.card * δ₂) - 1) * K h| ≤ 4 * x * (κ₄ * V) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = κ₄ * (4 * x * V) := by ring
  calc |2 * (∑ j : Fin m, ∑ t ∈ T, (Pjt j t - Mt t)) / Qnorm ε x m T₂ T +
        4 * x * ∑ h : AuxH e, (Cc h / (T.card * δ₂) - 1) * K h|
      ≤ |2 * (∑ j : Fin m, ∑ t ∈ T, (Pjt j t - Mt t)) / Qnorm ε x m T₂ T| +
        |4 * x * ∑ h : AuxH e, (Cc h / (T.card * δ₂) - 1) * K h| := abs_add_le _ _
    _ ≤ 4 * E₀ / δ₂ + κ₄ * (4 * x * V) := add_le_add hfirst hsecond
    _ = κ₄ * (4 * x * V) + 4 * E₀ / δ₂ := add_comm _ _

end Assembly

/-! ## `prop:one-shift` -/

section Final

open Filter

/-- `x^a exp(-x^c) → 0`. -/
lemma eventually_rpow_mul_exp_le (a c η : ℝ) (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, x ^ a * Real.exp (-(x ^ c)) ≤ η := by
  have h := eventually_powers (A := 1) (a := c) (b1 := c / 2) (b2 := 0) (-Real.log η)
    (|a| / (c / 2)) 0 one_pos hc (by linarith) hc
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hlog : a * Real.log x ≤ |a| / (c / 2) * x ^ (c / 2) := by
    have h1 := Real.log_le_rpow_div hx0.le (by positivity : 0 < c / 2)
    have h0 := Real.log_nonneg hx1
    calc a * Real.log x ≤ |a| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self a) h0
      _ ≤ |a| * (x ^ (c / 2) / (c / 2)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
      _ = |a| / (c / 2) * x ^ (c / 2) := by ring
  rw [Real.rpow_def_of_pos hx0, ← Real.exp_add]
  calc Real.exp (Real.log x * a + -(x ^ c)) ≤ Real.exp (Real.log η) :=
        Real.exp_le_exp.2 (by nlinarith)
    _ = η := Real.exp_log hη

-- The proof is one long calculation with many local definitions in scope.
set_option maxHeartbeats 1000000 in
/-- `prop:one-shift`. Fix `ε` and the window exponent `J`. The error in `eq:one-shift` tends to
zero as `x → ∞`, uniformly in the window `[U, U^J]` containing `x`, the primes `q, d` of
`prop:field-window` on that window, the sets `T₂` and `T`, the shift, the weights and the
nodes. -/
theorem one_shift (ε J : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 52) (_hJ : 1 < J) :
    ∀ η > 0, ∃ X₀ : ℝ, ∀ (U : ℝ) (q d : ℕ) (_ : Fact q.Prime) (_ : Fact d.Prime),
      FieldWindowAt ε J U q d → ∀ x ∈ Set.Icc U (U ^ J), X₀ ≤ x →
      ∀ e : ℕ, IsLeastPowTwoExp e (x ^ (2 + 8 * ε)) →
      ∀ T₂ T : Finset (AuxH e), (2 : ℝ) ^ e * x ^ (-ε) ≤ T₂.card → WeightCount ε x T₂ T →
      ∀ (u₀ : AuxH e) (m : ℕ), 1 ≤ m → ∀ (a : AuxH e → ℝ) (w : Fin m → AuxGal e → ℝ),
        WeightRanges ε x T₂ T u₀ a w →
        |excess q d e T a w / Qnorm ε x m T₂ T -
          4 * ∑ h : AuxH e, Fy q d e x (Multiplicative.ofAdd 1, 1, h)| ≤ η := by
  intro η hη
  set c₀ : ℝ := Real.log 4 + 4 with hc₀
  have hc₀pos : 0 < c₀ := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4); linarith
  set c₁ : ℝ := 11 + c₀ with hc₁
  set c₂ : ℝ := 4 + 8 * c₀ with hc₂
  set C₃ : ℝ := 16 * c₁ * Real.sqrt (48 / ε) with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  -- eventual facts
  have h1 : ∀ᶠ x : ℝ in atTop,
      x ^ (4 + 9 * ε) * Real.exp (-(x ^ (ε / 8))) ≤ min 1 (η / 128) :=
    eventually_rpow_mul_exp_le _ _ _ (by positivity) (by positivity)
  have h2 : ∀ᶠ x : ℝ in atTop, C₃ * x ^ (-(125 * ε / 48)) ≤ η / 4 := by
    have t := (tendsto_rpow_neg_atTop (by positivity : 0 < 125 * ε / 48)).const_mul C₃
    rw [mul_zero] at t
    exact t.eventually (eventually_le_nhds (by positivity))
  have h3 : ∀ᶠ x : ℝ in atTop, (8 * c₂ + 4 * c₁) * x ^ (-(1 - 4 * ε / 3)) ≤ η / 4 := by
    have t := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - 4 * ε / 3)).const_mul (8 * c₂ + 4 * c₁)
    rw [mul_zero] at t
    exact t.eventually (eventually_le_nhds (by positivity))
  have h4 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ (ε / 3) := by
    have h := eventually_powers (A := 1) (a := ε / 3) (b1 := ε / 6) (b2 := 0) 0 (1 / (ε / 6)) 0
      one_pos (by positivity) (by linarith) (by positivity)
    filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
    have := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) (by positivity : 0 < ε / 6)
    have e : x ^ (ε / 6) / (ε / 6) = 1 / (ε / 6) * x ^ (ε / 6) := by ring
    linarith
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (h1.and (h2.and (h3.and (h4.and (eventually_ge_atTop 2)))))
  refine ⟨X₀, ?_⟩
  intro U q d hq hd hFW x hxU hxX e he T₂ T hT₂ hWC u₀ m hm a w hWR
  obtain ⟨hθ, hκ, hpow, hlogx, hx2⟩ := hX₀ x hxX
  obtain ⟨hqd, -, hlarge⟩ := hFW
  have hthin := hlarge x hxU e he
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hr : ∀ a b : ℝ, x ^ a * x ^ b = x ^ (a + b) := fun a b => (Real.rpow_add hx0 a b).symm
  have hmono : ∀ a b : ℝ, a ≤ b → x ^ a ≤ x ^ b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_le hx1 hab
  have hpos : ∀ a : ℝ, 0 < x ^ a := fun a => Real.rpow_pos_of_pos hx0 a
  have hone : ∀ a : ℝ, 0 ≤ a → 1 ≤ x ^ a := fun a ha => Real.one_le_rpow hx1 ha
  -- `e ≥ 1` and the size of `n = 2^e`
  have he1 : 1 ≤ e := by
    by_contra h0
    have : e = 0 := by omega
    subst this
    have h1' : x ^ (2 + 8 * ε) ≤ 1 := by simpa using he.1
    have h2' : 1 < x ^ (2 + 8 * ε) := Real.one_lt_rpow (by linarith) (by linarith)
    linarith
  set n : ℝ := (2 : ℝ) ^ e with hn
  have hn0 : 0 < n := by positivity
  have hXn : x ^ (2 + 8 * ε) ≤ n := he.1
  have hn2 : n ≤ 2 * x ^ (2 + 8 * ε) := by
    have := he.2 (e - 1) (by omega)
    calc n = 2 * 2 ^ (e - 1) := by
          rw [hn, ← pow_succ']; congr 1; omega
      _ ≤ 2 * x ^ (2 + 8 * ε) := by linarith
  set ω : ℝ := Real.exp (-(x ^ (ε / 8))) with hω
  have hω0 : 0 < ω := Real.exp_pos _
  set θ : ℝ := x ^ (4 + 9 * ε) * ω with hθdef
  have hθ1 : θ ≤ 1 := hθ.trans (min_le_left _ _)
  have hθη : θ ≤ η / 128 := hθ.trans (min_le_right _ _)
  have hθ0 : 0 ≤ θ := by positivity
  set S : ℝ := x ^ (ε / 3) with hS
  have hS1 : 1 ≤ S := hone _ (by positivity)
  have hxZ : x ≤ Real.exp (x ^ (ε / 3)) :=
    calc x = Real.exp (Real.log x) := (Real.exp_log hx0).symm
      _ ≤ Real.exp (x ^ (ε / 3)) := Real.exp_le_exp.2 hlogx
  have hωθ : ω ≤ θ := le_mul_of_one_le_left hω0.le (hone (4 + 9 * ε) (by linarith))
  have hnω : n * ω ≤ 2 * θ := by
    have h1' : n * ω ≤ 2 * x ^ (2 + 8 * ε) * ω := mul_le_mul_of_nonneg_right hn2 hω0.le
    have h2' : x ^ (2 + 8 * ε) ≤ x ^ (4 + 9 * ε) := hmono _ _ (by linarith)
    calc n * ω ≤ 2 * x ^ (2 + 8 * ε) * ω := h1'
      _ ≤ 2 * x ^ (4 + 9 * ε) * ω :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2' (by norm_num)) hω0.le
      _ = 2 * θ := by rw [hθdef]; ring
  -- the sets
  have hN₂ : (0 : ℝ) < T₂.card := lt_of_lt_of_le (mul_pos hn0 (hpos _)) hT₂
  have hT₂card : 0 < T₂.card := by exact_mod_cast hN₂
  obtain ⟨hTlo, -, hTs⟩ := hWC
  have hNT : (0 : ℝ) < T.card :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < x ^ (-(ε / 8)) * 2 ^ e / 2) hTlo
  have hTcard : 0 < T.card := by exact_mod_cast hNT
  have hB := one_shift_bound q d e hqd he1 hx2 hxZ hm T₂ T hT₂card hTcard u₀ a w hWR hthin hTs
  rw [Real.log_exp] at hB
  refine hB.trans ?_
  -- the variation bound
  set V : ℝ := (4 * 2 ^ e + 1) * ω + (Real.log 4 + 4) + 2 * x ^ (ε / 3) with hV
  have hV0 : 0 ≤ V := by positivity
  have hVle : V ≤ c₁ * S := by
    have e9 : (4 * n + 1) * ω = 4 * (n * ω) + ω := by ring
    have h9 : (4 * n + 1) * ω ≤ 9 := by rw [e9]; linarith
    have hc : c₀ ≤ c₀ * S := le_mul_of_one_le_right hc₀pos.le hS1
    have ec : c₁ * S = 11 * S + c₀ * S := by rw [hc₁]; ring
    rw [hV, ec]
    linarith
  set δ₂ : ℝ := (T₂.card : ℝ) / 2 ^ e with hδ₂
  have hδ0 : 0 < δ₂ := by positivity
  have hPδ : 1 ≤ x ^ ε * δ₂ := by
    rw [hδ₂, ← mul_div_assoc, le_div_iff₀ hn0, one_mul]
    have := mul_le_mul_of_nonneg_left hT₂ (hpos ε).le
    rw [← mul_assoc, mul_comm (x ^ ε) n, mul_assoc, hr, add_neg_cancel, Real.rpow_zero,
      mul_one] at this
    exact this
  -- the pair error
  set E₀ : ℝ := 4 * 2 ^ e * x * ω + 2 * x * ((4 + 8 * (Real.log 4 + 4)) / x ^ 2) + V / x with hE₀
  have hE₀0 : 0 ≤ E₀ := by positivity
  have hEδ : 4 * E₀ / δ₂ ≤ 4 * E₀ * x ^ ε := by
    rw [div_le_iff₀ hδ0]
    calc 4 * E₀ = 4 * E₀ * 1 := by ring
      _ ≤ 4 * E₀ * (x ^ ε * δ₂) := mul_le_mul_of_nonneg_left hPδ (by positivity)
      _ = 4 * E₀ * x ^ ε * δ₂ := by ring
  have hE1 : 4 * E₀ * x ^ ε ≤ 32 * θ + (8 * c₂ + 4 * c₁) * x ^ (-(1 - 4 * ε / 3)) := by
    have t1 : 4 * (4 * n * x * ω) * x ^ ε ≤ 32 * θ := by
      have e1 : x * x ^ ε * x ^ (2 + 8 * ε) = x ^ (3 + 9 * ε) := by
        nth_rewrite 1 [← Real.rpow_one x]
        rw [hr, hr]; congr 1; ring
      have e2 : x ^ (3 + 9 * ε) ≤ x ^ (4 + 9 * ε) := hmono _ _ (by linarith)
      have e3 : 4 * (4 * n * x * ω) * x ^ ε ≤ 16 * (2 * x ^ (2 + 8 * ε)) * (x * x ^ ε) * ω := by
        have h0 : 0 ≤ x * x ^ ε * ω := by positivity
        have h1' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn2 h0)
          (by norm_num : (0 : ℝ) ≤ 16)
        calc 4 * (4 * n * x * ω) * x ^ ε = 16 * (n * (x * x ^ ε * ω)) := by ring
          _ ≤ 16 * (2 * x ^ (2 + 8 * ε) * (x * x ^ ε * ω)) := h1'
          _ = 16 * (2 * x ^ (2 + 8 * ε)) * (x * x ^ ε) * ω := by ring
      have e4 : 16 * (2 * x ^ (2 + 8 * ε)) * (x * x ^ ε) * ω = 32 * (x ^ (3 + 9 * ε) * ω) := by
        rw [← e1]; ring
      rw [e4] at e3
      have := mul_le_mul_of_nonneg_right e2 hω0.le
      linarith
    have t2 : 4 * (2 * x * (c₂ / x ^ 2)) * x ^ ε ≤ 8 * c₂ * x ^ (-(1 - 4 * ε / 3)) := by
      have e1 : 4 * (2 * x * (c₂ / x ^ 2)) * x ^ ε = 8 * c₂ * (x ^ ε * x ^ (-1 : ℝ)) := by
        rw [Real.rpow_neg_one]; field_simp; ring
      rw [e1, hr]
      have := hmono (ε + -1) (-(1 - 4 * ε / 3)) (by linarith)
      have hc20 : 0 ≤ 8 * c₂ := by positivity
      exact mul_le_mul_of_nonneg_left this hc20
    have t3 : 4 * (V / x) * x ^ ε ≤ 4 * c₁ * x ^ (-(1 - 4 * ε / 3)) := by
      have e1 : 4 * (c₁ * S / x) * x ^ ε = 4 * c₁ * x ^ (-(1 - 4 * ε / 3)) := by
        have : S / x * x ^ ε = x ^ (-(1 - 4 * ε / 3)) := by
          rw [hS, div_eq_mul_inv, ← Real.rpow_neg_one, hr, hr]; congr 1; ring
        calc 4 * (c₁ * S / x) * x ^ ε = 4 * c₁ * (S / x * x ^ ε) := by ring
          _ = 4 * c₁ * x ^ (-(1 - 4 * ε / 3)) := by rw [this]
      rw [← e1]
      have : V / x ≤ c₁ * S / x := div_le_div_of_nonneg_right hVle hx0.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num)) (hpos ε).le
    have esplit : 4 * E₀ * x ^ ε = 4 * (4 * n * x * ω) * x ^ ε +
        4 * (2 * x * (c₂ / x ^ 2)) * x ^ ε + 4 * (V / x) * x ^ ε := by
      rw [hE₀, hc₂, hc₀, hn]; ring
    rw [esplit]
    linarith
  -- the translate term
  have hκV : 4 * Real.sqrt (12 * Real.log (2 ^ e) / (x ^ (-(ε / 8)) * T₂.card)) * (4 * x * V) ≤
      C₃ * x ^ (-(125 * ε / 48)) := by
    have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hlogn : Real.log ((2 : ℝ) ^ e) ≤ 4 * Real.log x := by
      have h1' : Real.log ((2 : ℝ) ^ e) ≤ Real.log (2 * x ^ (2 + 8 * ε)) :=
        Real.log_le_log hn0 hn2
      rw [Real.log_mul (by norm_num) (hpos _).ne', Real.log_rpow hx0] at h1'
      have h2' : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
      have h3' : (2 + 8 * ε) * Real.log x ≤ 3 * Real.log x :=
        mul_le_mul_of_nonneg_right (by linarith) hlogx0
      linarith
    have hlogP : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx0.le hε
    have hden : x ^ (2 + 55 * ε / 8) ≤ x ^ (-(ε / 8)) * T₂.card := by
      have h1' : x ^ (-(ε / 8)) * (x ^ (2 + 8 * ε) * x ^ (-ε)) ≤ x ^ (-(ε / 8)) * T₂.card :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hXn (hpos _).le).trans hT₂) (hpos _).le
      rw [hr, hr] at h1'
      have : -(ε / 8) + (2 + 8 * ε + -ε) = 2 + 55 * ε / 8 := by ring
      rwa [this] at h1'
    have hA : 12 * Real.log (2 ^ e) / (x ^ (-(ε / 8)) * T₂.card) ≤
        (Real.sqrt (48 / ε) * x ^ (-(1 + 47 * ε / 16))) ^ 2 := by
      have e1 : (Real.sqrt (48 / ε) * x ^ (-(1 + 47 * ε / 16))) ^ 2 =
          48 / ε * x ^ (-(2 + 47 * ε / 8)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), sq, hr]; congr 2; ring
      have e2 : 48 * (x ^ ε / ε) / x ^ (2 + 55 * ε / 8) = 48 / ε * x ^ (-(2 + 47 * ε / 8)) := by
        have : x ^ ε / x ^ (2 + 55 * ε / 8) = x ^ (-(2 + 47 * ε / 8)) := by
          rw [← Real.rpow_sub hx0]; congr 1; ring
        calc 48 * (x ^ ε / ε) / x ^ (2 + 55 * ε / 8)
            = 48 / ε * (x ^ ε / x ^ (2 + 55 * ε / 8)) := by ring
          _ = 48 / ε * x ^ (-(2 + 47 * ε / 8)) := by rw [this]
      rw [e1, ← e2]
      refine div_le_div₀ (by positivity) ?_ (hpos _) hden
      linarith
    have hsqrt : Real.sqrt (12 * Real.log (2 ^ e) / (x ^ (-(ε / 8)) * T₂.card)) ≤
        Real.sqrt (48 / ε) * x ^ (-(1 + 47 * ε / 16)) := by
      refine (Real.sqrt_le_sqrt hA).trans ?_
      rw [Real.sqrt_sq (by positivity)]
    have e3 : 4 * (Real.sqrt (48 / ε) * x ^ (-(1 + 47 * ε / 16))) * (4 * x * (c₁ * S)) =
        C₃ * x ^ (-(125 * ε / 48)) := by
      have : x ^ (-(1 + 47 * ε / 16)) * x * S = x ^ (-(125 * ε / 48)) := by
        nth_rewrite 2 [← Real.rpow_one x]
        rw [hS, hr, hr]; congr 1; ring
      calc 4 * (Real.sqrt (48 / ε) * x ^ (-(1 + 47 * ε / 16))) * (4 * x * (c₁ * S))
          = 16 * c₁ * Real.sqrt (48 / ε) * (x ^ (-(1 + 47 * ε / 16)) * x * S) := by ring
        _ = C₃ * x ^ (-(125 * ε / 48)) := by rw [this]
    rw [← e3]
    have hsq0 : 0 ≤ Real.sqrt (12 * Real.log (2 ^ e) / (x ^ (-(ε / 8)) * T₂.card)) :=
      Real.sqrt_nonneg _
    have hc₁0 : 0 < c₁ := by positivity
    have hxV : 4 * x * V ≤ 4 * x * (c₁ * S) :=
      mul_le_mul_of_nonneg_left hVle (by positivity)
    have hxV0 : 0 ≤ 4 * x * V := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hxV hxV0 (by positivity)
  linarith

end Final

end JustRH
