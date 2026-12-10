import Mathlib
import JustRHLean.AuxiliaryField
import JustRHLean.StageCommon

/-!
# Real primitive characters whose conductor contains a prime `q ≡ 3 (mod 4)` exactly once

`factor_tw`: if `q ≡ 3 (mod 4)` is prime, `gcd(t, q) = 1`, and `χ` is a real primitive character
modulo `t q`, then `χ = tw θ q` for a real primitive character `θ` modulo `t`. Here
`tw θ q = θ · (·/q)` is the upstream twist. This is the classification step behind Corollary 5.13
(`realbox`) of the long manuscript: the real primitive characters met in Proposition 4.2 are twists
of the characters in the box count.

`Geta_chiNeg_eq`: `Geta (chiNeg q) = Gchi (tw one1 q)`; the two differ in the name of the level
(`q` and `1 * q`).
-/

noncomputable section

namespace JustRH

open DirichletCharacter
open Formalism.HermitianLattices.ZeroFreeRegionGL2

/-- Two residues modulo `t q` that agree modulo `t` and modulo `q` are equal. -/
lemma eq_of_cast_eq {t q : ℕ} [NeZero (t * q)] (hc : Nat.Coprime t q) (x y : ZMod (t * q))
    (h1 : ZMod.castHom (Dvd.intro q rfl : t ∣ t * q) (ZMod t) x =
      ZMod.castHom (Dvd.intro q rfl : t ∣ t * q) (ZMod t) y)
    (h2 : ZMod.castHom (Dvd.intro_left t rfl : q ∣ t * q) (ZMod q) x =
      ZMod.castHom (Dvd.intro_left t rfl : q ∣ t * q) (ZMod q) y) : x = y := by
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y] at h1 h2 ⊢
  simp only [map_natCast] at h1 h2
  have e1 : x.val ≡ y.val [MOD t] := (ZMod.natCast_eq_natCast_iff _ _ _).1 h1
  have e2 : x.val ≡ y.val [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).1 h2
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 ((Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨e1, e2⟩)

lemma qc_sq (q : ℕ) [Fact q.Prime] : qc q ^ 2 = 1 :=
  ((quadraticChar_isQuadratic (ZMod q)).comp (Int.castRingHom ℂ)).sq_eq_one

/-- A real character has square `1`. -/
lemma sq_eq_one_of_real {N : ℕ} {χ : DirichletCharacter ℂ N} (hr : IsRealChar χ) : χ ^ 2 = 1 := by
  refine MulChar.ext fun a => ?_
  have h := real_unit_sq hr a
  have h' := congrArg Units.val h
  simp only [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, Units.val_one] at h'
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  exact h'

/-- A character with square `1` is real. -/
lemma real_of_sq_eq_one {N : ℕ} {χ : DirichletCharacter ℂ N} (h : χ ^ 2 = 1) : IsRealChar χ := by
  intro a
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have h1 : χ (u : ZMod N) ^ 2 = 1 := by
      rw [← MulChar.pow_apply_coe, h, MulChar.one_apply_coe]
    have h2 : χ (u : ZMod N) * χ (u : ZMod N) = 1 := by rw [← sq]; exact h1
    rcases mul_self_eq_one_iff.1 h2 with h3 | h3 <;> simp [h3]
  · rw [MulChar.map_nonunit χ ha]; simp

/-- The kernel alternative: a real character modulo `t q` is trivial on the residues `≡ 1 (mod t)`
or agrees there with the quadratic character of `q`. -/
lemma real_ker_alternative {t q : ℕ} [hF : Fact q.Prime] [NeZero t] (hq4 : q % 4 = 3)
    (hc : Nat.Coprime t q) (χ : DirichletCharacter ℂ (t * q)) (hr : IsRealChar χ) :
    χ.FactorsThrough t ∨
      (χ * changeLevel (Dvd.intro_left t rfl : q ∣ t * q) (qc q)).FactorsThrough t := by
  have hdt : t ∣ t * q := Dvd.intro q rfl
  have hdq : q ∣ t * q := Dvd.intro_left t rfl
  set ft := ZMod.castHom hdt (ZMod t) with hft
  set fq := ZMod.castHom hdq (ZMod q) with hfq
  set e := q / 2 with he
  have hodd : Odd e := by
    rw [he, Nat.odd_iff]; omega
  have hq2 : q ≠ 2 := by rintro rfl; norm_num at hq4
  -- values of χ on units
  have hreal : ∀ u : (ZMod (t * q))ˣ, χ (u : ZMod (t * q)) = 1 ∨ χ (u : ZMod (t * q)) = -1 := by
    intro u
    have h := congrArg Units.val (real_unit_sq hr u)
    simp only [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, Units.val_one] at h
    exact mul_self_eq_one_iff.1 (by rw [← sq]; exact h)
  have hpow : ∀ u : (ZMod (t * q))ˣ, χ ((u : ZMod (t * q)) ^ e) = χ (u : ZMod (t * q)) := by
    intro u
    rw [map_pow]
    rcases hreal u with h | h
    · rw [h, one_pow]
    · rw [h, hodd.neg_one_pow]
  have hker : ∀ u : (ZMod (t * q))ˣ, u ∈ (ZMod.unitsMap hdt).ker → ft (u : ZMod (t * q)) = 1 := by
    intro u hu
    have := congrArg Units.val (MonoidHom.mem_ker.1 hu)
    simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_coe, Units.val_one] at this
    exact this
  have hfq_ne : ∀ u : (ZMod (t * q))ˣ, fq (u : ZMod (t * q)) ≠ 0 := fun u =>
    (u.isUnit.map fq).ne_zero
  have heuler : ∀ u : (ZMod (t * q))ˣ, fq ((u : ZMod (t * q)) ^ e) =
      ((quadraticChar (ZMod q) (fq (u : ZMod (t * q))) : ℤ) : ZMod q) := by
    intro u
    rw [map_pow, quadraticChar_eq_pow_of_char_ne_two' (by rw [ZMod.ringChar_zmod_n]; exact hq2),
      ZMod.card]
  have hqcval : ∀ u : (ZMod (t * q))ˣ,
      changeLevel hdq (qc q) (u : ZMod (t * q)) =
        ((quadraticChar (ZMod q) (fq (u : ZMod (t * q))) : ℤ) : ℂ) := by
    intro u
    rw [changeLevel_eq_cast_of_dvd (qc q) hdq u]
    unfold qc
    rw [MulChar.ringHomComp_apply]
    rfl
  -- a unit of the kernel with trivial quadratic symbol has `u^e = 1`
  have hone : ∀ u : (ZMod (t * q))ˣ, u ∈ (ZMod.unitsMap hdt).ker →
      quadraticChar (ZMod q) (fq (u : ZMod (t * q))) = 1 → χ (u : ZMod (t * q)) = 1 := by
    intro u hu h1
    have hx : (u : ZMod (t * q)) ^ e = 1 := by
      refine eq_of_cast_eq hc _ _ ?_ ?_
      · change ft ((u : ZMod (t * q)) ^ e) = ft 1
        rw [map_pow, hker u hu, one_pow, map_one]
      · change fq ((u : ZMod (t * q)) ^ e) = fq 1
        rw [heuler u, h1, map_one]; simp
    rw [← hpow u, hx, map_one]
  by_cases hall : ∀ u ∈ (ZMod.unitsMap hdt).ker, MulChar.toUnitHom χ u = 1
  · left
    rw [factorsThrough_iff_ker_unitsMap hdt]
    intro u hu
    exact MonoidHom.mem_ker.2 (hall u hu)
  · right
    push Not at hall
    obtain ⟨u₀, hu₀, hχu₀⟩ := hall
    have hχ0 : χ (u₀ : ZMod (t * q)) = -1 := by
      rcases hreal u₀ with h | h
      · exfalso; apply hχu₀; ext; simpa [MulChar.coe_toUnitHom] using h
      · exact h
    have hq0 : quadraticChar (ZMod q) (fq (u₀ : ZMod (t * q))) = -1 := by
      rcases quadraticChar_dichotomy (hfq_ne u₀) with h | h
      · exfalso
        have := hone u₀ hu₀ h
        rw [hχ0] at this
        norm_num at this
      · exact h
    rw [factorsThrough_iff_ker_unitsMap hdt]
    intro u hu
    rw [MonoidHom.mem_ker]
    ext
    rw [MulChar.coe_toUnitHom, Units.val_one, MulChar.mul_apply, hqcval u]
    rcases quadraticChar_dichotomy (hfq_ne u) with h | h
    · rw [hone u hu h, h]; simp
    · have hx : (u : ZMod (t * q)) ^ e = (u₀ : ZMod (t * q)) ^ e := by
        refine eq_of_cast_eq hc _ _ ?_ ?_
        · change ft ((u : ZMod (t * q)) ^ e) = ft ((u₀ : ZMod (t * q)) ^ e)
          rw [map_pow, map_pow, hker u hu, hker u₀ hu₀]
        · change fq ((u : ZMod (t * q)) ^ e) = fq ((u₀ : ZMod (t * q)) ^ e)
          rw [heuler u, heuler u₀, h, hq0]
      have : χ (u : ZMod (t * q)) = -1 := by
        rw [← hpow u, hx, hpow u₀, hχ0]
      rw [this, h]; simp

/-- A real primitive character modulo `t q` is the twist of a real primitive character modulo `t`
by the quadratic character of `q`. -/
theorem factor_tw {t q : ℕ} [hF : Fact q.Prime] [NeZero t] (hq4 : q % 4 = 3)
    (hc : Nat.Coprime t q) (χ : DirichletCharacter ℂ (t * q)) (hp : χ.IsPrimitive)
    (hr : IsRealChar χ) :
    ∃ θ : DirichletCharacter ℂ t, θ.IsPrimitive ∧ θ ^ 2 = 1 ∧ χ = tw θ q := by
  have hdt : t ∣ t * q := Dvd.intro q rfl
  have hdq : q ∣ t * q := Dvd.intro_left t rfl
  have hq1 : 1 < q := hF.out.one_lt
  have ht0 : 0 < t := Nat.pos_of_ne_zero (NeZero.ne t)
  have hcond : χ.conductor = t * q := hp
  rcases real_ker_alternative hq4 hc χ hr with h | h
  · exfalso
    have h1 : χ.conductor ∣ t := conductor_dvd_of_mem_conductorSet χ h
    rw [hcond] at h1
    have := Nat.le_of_dvd ht0 h1
    nlinarith
  · set ψ := χ * changeLevel hdq (qc q) with hψ
    set θ := h.χ₀ with hθ
    have hψθ : ψ = changeLevel hdt θ := h.eq_changeLevel
    have hcl2 : changeLevel hdq (qc q) ^ 2 = 1 := by
      rw [← map_pow, qc_sq, map_one]
    have hχ : χ = tw θ q := by
      unfold tw
      rw [← hψθ, hψ, mul_assoc, ← sq, hcl2, mul_one]
    have hχ2 : χ ^ 2 = 1 := sq_eq_one_of_real hr
    have hθ2 : θ ^ 2 = 1 := by
      apply changeLevel_injective hdt
      rw [map_pow, ← hψθ, hψ, mul_pow, hχ2, hcl2, mul_one, map_one]
    refine ⟨θ, ?_, hθ2, hχ⟩
    -- primitivity
    have h1 : χ.conductor ∣ Nat.lcm (changeLevel hdt θ).conductor
        (changeLevel hdq (qc q)).conductor := by
      have := conductor_mul_dvd_lcm_conductor (changeLevel hdt θ) (changeLevel hdq (qc q))
      have e : χ = changeLevel hdt θ * changeLevel hdq (qc q) := hχ
      rw [← e] at this
      exact this
    rw [conductor_changeLevel, conductor_changeLevel, hcond] at h1
    have h2 : (qc q).conductor ∣ q := conductor_dvd_level _
    have h3 : θ.conductor ∣ t := conductor_dvd_level _
    have h4 : t * q ∣ θ.conductor * q :=
      h1.trans (Nat.lcm_dvd (Dvd.intro q rfl) (h2.trans (Dvd.intro_left _ rfl)))
    have h5 : t ∣ θ.conductor := Nat.dvd_of_mul_dvd_mul_right (by omega) h4
    exact Nat.dvd_antisymm h3 h5

/-- `Geta` for characters at equal levels that agree on the natural numbers. -/
lemma Geta_congr_level {M N : ℕ} [NeZero M] [NeZero N] (h : M = N) (χ : DirichletCharacter ℂ M)
    (η : DirichletCharacter ℂ N) (hχ : ∀ n : ℕ, χ (n : ZMod M) = η (n : ZMod N)) (y : ℝ) :
    Geta χ y = Geta η y := by
  subst h
  have : χ = η := by
    refine MulChar.ext' fun a => ?_
    rw [← ZMod.natCast_zmod_val a]
    exact hχ _
  rw [this]

lemma tw_one1_apply (q : ℕ) [Fact q.Prime] (n : ℕ) :
    tw one1 q (n : ZMod (1 * q)) = chiNeg q (n : ZMod q) := by
  rw [twist_evaluation_formula 1 one1 q n]
  have h1 : one1 ((n : ℕ) : ZMod 1) = 1 := by
    unfold one1
    exact MulChar.one_apply (isUnit_of_subsingleton _)
  rw [h1, one_mul, ← jacobiSym.legendreSym.to_jacobiSym q (n : ℤ)]
  unfold chiNeg legendreSym
  rw [MulChar.ringHomComp_apply]
  simp

/-- `G_{χ_{-q}}` in the two notations. -/
lemma Geta_chiNeg_eq (q : ℕ) [Fact q.Prime] (y : ℝ) :
    Geta (chiNeg q) y = Gchi (tw one1 q) y := by
  have h : Geta (tw one1 q) y = Geta (chiNeg q) y :=
    Geta_congr_level (one_mul q) (tw one1 q) (chiNeg q) (tw_one1_apply q) y
  rw [← h]
  rfl

end JustRH
