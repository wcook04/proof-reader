import Mathlib
import JustRHLean.Criterion

/-!
# JustRH, Section 4: the auxiliary field

`prop:aux-field` and the reduction of `prop:field-window`. `aux_field` is proved, through the
coordinate description `aux_field_galois`: `E` sits inside `ℚ(ζ_N)`, `N = Mqd`, and `Gal(E/ℚ)` is
computed by restricting `σ_a : ζ_N ↦ ζ_N^a`, using quadratic Gauss sums for `√-d` and `√-q`.
`field_window` itself is stated and proved in `FieldWindow.lean`. `field_window_of_inputs` proves
its conclusion from the results of §5 that §4 cites (`Prop53Input`, `TrivialDecayInput`,
`Stage1Input`, `Stage2Input`).

Conventions.
* `n = 2^e`, `M = 4n`, `ζ_M = exp(2πi/M)`.
* The field `E = K_e(√-d, √-q)` is realized as a subfield of `ℂ`, with `√-ℓ = i√ℓ`.
* The group `𝒢 = (ℤ/2ℤ)² × H` is written multiplicatively: the coordinate `(i, j, h)` of the
  manuscript is `(ofAdd i, ofAdd j, h)`, and `c = (1,1,0)` is `(ofAdd 1, ofAdd 1, 1)`.
-/

noncomputable section

namespace JustRH

open Complex

/-! ## The primes -/

/-- The conditions of §4 on the primes `q, d` (their primality enters as `Fact` instances):
`q ≠ d`, `q ≡ 3 (mod 8)`, `d ≡ 7 (mod 16)`, `d ≡ -1 (mod q)`. -/
structure AuxPrimes (q d : ℕ) : Prop where
  ne : q ≠ d
  q_mod : q % 8 = 3
  d_mod : d % 16 = 7
  d_neg_one : q ∣ d + 1

/-- `χ_{-ℓ}`, whose value at `a` is the Legendre symbol `(a/ℓ)`. -/
def chiNeg (ℓ : ℕ) [Fact ℓ.Prime] : DirichletCharacter ℂ ℓ :=
  (quadraticChar (ZMod ℓ)).ringHomComp (Int.castRingHom ℂ)

/-- The product `χ_{-q} χ_{-d}`, at level `qd`. -/
def chiNegProd (q d : ℕ) [Fact q.Prime] [Fact d.Prime] : DirichletCharacter ℂ (q * d) :=
  DirichletCharacter.changeLevel (dvd_mul_right q d) (chiNeg q) *
    DirichletCharacter.changeLevel (dvd_mul_left d q) (chiNeg d)

/-! ## The field and its group -/

/-- `M = 4n` with `n = 2^e`. -/
abbrev levelM (e : ℕ) : ℕ := 4 * 2 ^ e

/-- `H = (ℤ/Mℤ)ˣ / {±1}`. -/
abbrev AuxH (e : ℕ) : Type :=
  (ZMod (levelM e))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (levelM e))ˣ)

/-- JustRH §4, first assertion of `prop:aux-field`: `H` is cyclic of order `n = 2^e`.
Mathlib's `ZMod.isCyclic_units_two_pow_quotient_neg_one` shows that the class of `5`
generates `(ℤ/2^kℤ)ˣ / ⟨-1⟩`; the order follows from `|(ℤ/2^(e+2)ℤ)ˣ| = 2^(e+1)` and
`|⟨-1⟩| = 2`. -/
theorem auxH_cyclic_card (e : ℕ) (he : 1 ≤ e) :
    IsCyclic (AuxH e) ∧ Nat.card (AuxH e) = 2 ^ e := by
  have hM : levelM e = 2 ^ (e + 2) := by rw [levelM, pow_add]; ring
  unfold AuxH
  rw [hM]
  refine ⟨inferInstance, ?_⟩
  have h4 : 4 ≤ 2 ^ (e + 2) := by
    rw [pow_add]; norm_num; exact Nat.one_le_two_pow
  have : Nontrivial (ZMod (2 ^ (e + 2))) := ZMod.nontrivial_iff.mpr (by omega)
  have hchar : ringChar (ZMod (2 ^ (e + 2))) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  -- `|G| = |G / ⟨-1⟩| · |⟨-1⟩|`, with `|G| = φ(2^(e+2)) = 2^(e+1)` and `|⟨-1⟩| = 2`.
  have hG := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.zpowers (-1 : (ZMod (2 ^ (e + 2)))ˣ))
  rw [Nat.card_zpowers, Units.orderOf_neg_one, ite_eq_right hchar,
    Nat.card_eq_fintype_card (α := (ZMod (2 ^ (e + 2)))ˣ), ZMod.card_units_eq_totient,
    Nat.totient_prime_pow Nat.prime_two (by omega), show e + 2 - 1 = e + 1 by omega,
    pow_succ] at hG
  omega

/-- `𝒢 = (ℤ/2ℤ)² × H`, written multiplicatively. -/
abbrev AuxGal (e : ℕ) : Type :=
  Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × AuxH e

/-- The sign `(-1)^i` of a coordinate `i ∈ ℤ/2ℤ`. -/
def coordSign (i : Multiplicative (ZMod 2)) : ℂ :=
  (-1) ^ (Multiplicative.toAdd i).val

/-- `ζ_M = exp(2πi/M)`. -/
def zetaM (e : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (levelM e : ℂ))

/-- The square root `√-ℓ = i√ℓ` in `ℂ`. -/
def sqrtNeg (ℓ : ℕ) : ℂ := Complex.I * (Real.sqrt ℓ : ℂ)

/-- `K_e = ℚ(ζ_M + ζ_M⁻¹)`. -/
def Ke (e : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {zetaM e + (zetaM e)⁻¹}

/-- `E = K_e(√-d, √-q)`. -/
def auxField (q d e : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {zetaM e + (zetaM e)⁻¹, sqrtNeg d, sqrtNeg q}

/-- `K_e(√(dq))`. -/
def auxRealField (q d e : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {zetaM e + (zetaM e)⁻¹, ((Real.sqrt (d * q) : ℝ) : ℂ)}

/-- The isomorphism `ℤˣ ≅ ℤ/2ℤ`, sending `-1` to `1`. -/
def unitsToZModTwo : ℤˣ →* Multiplicative (ZMod 2) where
  toFun u := if u = 1 then 1 else Multiplicative.ofAdd 1
  map_one' := by simp
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> decide

/-- The coordinate `i` with `(-1)^i = (a/ℓ)`, on units modulo a multiple `N` of `ℓ`. -/
def legendreCoord (ℓ N : ℕ) [Fact ℓ.Prime] (h : ℓ ∣ N) :
    (ZMod N)ˣ →* Multiplicative (ZMod 2) :=
  unitsToZModTwo.comp ((quadraticChar (ZMod ℓ)).toUnitHom.comp (ZMod.unitsMap h))

/-- The level `Mqd`. -/
abbrev auxLevel (q d e : ℕ) : ℕ := levelM e * q * d

/-- `(ℤ/Mqdℤ)ˣ → 𝒢`, `a ↦ (i, j, [a])` with `(-1)^i = χ_{-d}(a)` and `(-1)^j = χ_{-q}(a)`. -/
def coordHom (q d e : ℕ) [Fact q.Prime] [Fact d.Prime] :
    (ZMod (auxLevel q d e))ˣ →* AuxGal e :=
  (legendreCoord d _ (dvd_mul_left d _)).prod
    ((legendreCoord q _ (Dvd.dvd.mul_right (dvd_mul_left q _) d)).prod
      ((QuotientGroup.mk' _).comp
        (ZMod.unitsMap (Dvd.dvd.mul_right (dvd_mul_right (levelM e) q) d))))

/-! ## Galois theory of `E` -/

open Polynomial

lemma pow_congr_mod {x : ℂ} {N a b : ℕ} (hx : x ^ N = 1) (h : a ≡ b [MOD N]) : x ^ a = x ^ b := by
  rw [← Nat.mod_add_div a N, ← Nat.mod_add_div b N, show a % N = b % N from h, pow_add, pow_add,
    pow_mul, pow_mul, hx]
  simp

lemma units_val_cast {ℓ N : ℕ} [NeZero N] (h : ℓ ∣ N) (t : (ZMod N)ˣ) :
    ((ZMod.unitsMap h t : (ZMod ℓ)ˣ) : ZMod ℓ).val = (t : ZMod N).val % ℓ := by
  rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply, ZMod.cast_eq_val,
    ZMod.val_natCast]

lemma coordSign_unitsToZModTwo (v : ℤˣ) : coordSign (unitsToZModTwo v) = ((v : ℤ) : ℂ) := by
  rcases Int.units_eq_one_or v with rfl | rfl
  · simp [unitsToZModTwo, coordSign]
  · have h1 : ZMod.val (1 : ZMod 2) = 1 := rfl
    simp [unitsToZModTwo, coordSign, h1]

lemma coordSign_legendreCoord (ℓ N : ℕ) [Fact ℓ.Prime] [NeZero N] (h : ℓ ∣ N) (t : (ZMod N)ˣ) :
    coordSign (legendreCoord ℓ N h t) = chiNeg ℓ (ZMod.unitsMap h t : (ZMod ℓ)ˣ) := by
  rw [legendreCoord, MonoidHom.comp_apply, MonoidHom.comp_apply, coordSign_unitsToZModTwo]
  simp [chiNeg]

section Galois
set_option linter.unusedSectionVars false
variable (q d e : ℕ) [Fact q.Prime] [Fact d.Prime]

instance auxLevel_neZero : NeZero (auxLevel q d e) :=
  ⟨by simp [auxLevel, levelM, (Fact.out : q.Prime).ne_zero, (Fact.out : d.Prime).ne_zero]⟩

/-- `ζ_N = exp(2πi/N)` with `N = Mqd`. -/
def zetaN : ℂ := Complex.exp (2 * Real.pi * Complex.I / (auxLevel q d e : ℂ))

lemma zetaN_prim : IsPrimitiveRoot (zetaN q d e) (auxLevel q d e) :=
  Complex.isPrimitiveRoot_exp _ (NeZero.ne _)

/-- The cyclotomic field `ℚ(ζ_N)` inside `ℂ`. -/
def cycL : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {zetaN q d e}

instance : IsCyclotomicExtension {auxLevel q d e} ℚ (cycL q d e) :=
  (zetaN_prim q d e).intermediateField_adjoin_isCyclotomicExtension ℚ

instance : FiniteDimensional ℚ (cycL q d e) :=
  IsCyclotomicExtension.finiteDimensional {auxLevel q d e} ℚ _

instance : IsGalois ℚ (cycL q d e) := IsCyclotomicExtension.isGalois {auxLevel q d e} ℚ _

/-- `Gal(ℚ(ζ_N)/ℚ) ≃ (ℤ/Nℤ)ˣ`. -/
def autE : (cycL q d e ≃ₐ[ℚ] cycL q d e) ≃* (ZMod (auxLevel q d e))ˣ :=
  IsCyclotomicExtension.autEquivPow (cycL q d e)
    (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne _)))

/-- `ζ_N` as an element of `ℚ(ζ_N)`. -/
def zetaL : cycL q d e := ⟨zetaN q d e, IntermediateField.mem_adjoin_simple_self ℚ _⟩

lemma zetaL_prim : IsPrimitiveRoot (zetaL q d e) (auxLevel q d e) := by
  have := zetaN_prim q d e
  exact (IsPrimitiveRoot.coe_submonoidClass_iff).mp this

lemma autE_symm_zetaL (t : (ZMod (auxLevel q d e))ˣ) :
    (autE q d e).symm t (zetaL q d e) = zetaL q d e ^ (t : ZMod (auxLevel q d e)).val := by
  obtain ⟨i, -, hi⟩ := (IsCyclotomicExtension.zeta_spec (auxLevel q d e) ℚ (cycL q d e)).eq_pow_of_pow_eq_one
    (zetaL_prim q d e).pow_eq_one
  rw [← hi, map_pow, autE, IsCyclotomicExtension.autEquivPow_symm_apply_zeta, ← pow_mul, ← pow_mul,
    mul_comm]


lemma zetaN_pow_eq_exp {k ℓ : ℕ} (hkℓ : auxLevel q d e = k * ℓ) (hℓ : ℓ ≠ 0) (v : ℕ) :
    zetaN q d e ^ (k * v) = Complex.exp (2 * Real.pi * Complex.I * v / ℓ) := by
  have hk : k ≠ 0 := by
    intro hk; have := NeZero.ne (auxLevel q d e); rw [hkℓ, hk, zero_mul] at this; exact this rfl
  rw [zetaN, ← Complex.exp_natCast_mul, hkℓ]
  congr 1
  push_cast
  field_simp

lemma zetaM_eq : zetaM e = zetaN q d e ^ (q * d) := by
  have h := zetaN_pow_eq_exp q d e (k := q * d) (ℓ := levelM e)
    (by simp [auxLevel]; ring) (by simp [levelM]) 1
  rw [mul_one] at h
  rw [h, zetaM]; congr 1; push_cast; ring

lemma pow_mem_cycL (n : ℕ) : zetaN q d e ^ n ∈ cycL q d e :=
  pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) n

lemma zetaM_mem : zetaM e ∈ cycL q d e := by
  rw [zetaM_eq q d e]; exact pow_mem_cycL q d e _

lemma zetaM_add_inv_mem : zetaM e + (zetaM e)⁻¹ ∈ cycL q d e :=
  add_mem (zetaM_mem q d e) (inv_mem (zetaM_mem q d e))

/-- The quadratic Gauss sum `∑ₓ (x/ℓ) e(x/ℓ)`. -/
def gaussL (ℓ : ℕ) [Fact ℓ.Prime] : ℂ := gaussSum (chiNeg ℓ) (ZMod.stdAddChar (N := ℓ))

lemma chiNeg_apply (ℓ : ℕ) [Fact ℓ.Prime] (x : ZMod ℓ) :
    chiNeg ℓ x = ((quadraticChar (ZMod ℓ) x : ℤ) : ℂ) := rfl

lemma gaussL_eq (ℓ k : ℕ) [Fact ℓ.Prime] (hkℓ : auxLevel q d e = k * ℓ) :
    gaussL ℓ = ∑ x : ZMod ℓ, ((quadraticChar (ZMod ℓ) x : ℤ) : ℂ) * zetaN q d e ^ (k * x.val) := by
  unfold gaussL gaussSum
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [chiNeg_apply, ZMod.stdAddChar_apply, ZMod.toCircle_apply,
    zetaN_pow_eq_exp q d e hkℓ (Fact.out : ℓ.Prime).ne_zero]

lemma gaussL_mem (ℓ k : ℕ) [Fact ℓ.Prime] (hkℓ : auxLevel q d e = k * ℓ) :
    gaussL ℓ ∈ cycL q d e := by
  rw [gaussL_eq q d e ℓ k hkℓ]
  exact sum_mem fun x _ => mul_mem (intCast_mem _ _) (pow_mem_cycL q d e _)

lemma chiNeg_ne_one (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) : chiNeg ℓ ≠ 1 := by
  intro h
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod ℓ) (by rw [ZMod.ringChar_zmod_n]; exact hℓ)
  have h1 := congrArg (fun χ : MulChar (ZMod ℓ) ℂ => χ a) h
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  simp only [chiNeg_apply, ha] at h1
  rw [MulChar.one_apply (Ne.isUnit ha0)] at h1
  norm_num at h1

lemma gaussL_sq (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ % 4 = 3) : gaussL ℓ ^ 2 = -(ℓ : ℂ) := by
  have h2 : ℓ ≠ 2 := by rintro rfl; norm_num at hℓ
  rw [gaussL, gaussSum_sq (chiNeg_ne_one ℓ h2) ((quadraticChar_isQuadratic _).comp _)
    (ZMod.isPrimitive_stdAddChar ℓ), chiNeg_apply, quadraticChar_neg_one
    (by rw [ZMod.ringChar_zmod_n]; exact h2), ZMod.card, ZMod.χ₄_nat_three_mod_four hℓ]
  simp

lemma sqrtNeg_sq (ℓ : ℕ) : sqrtNeg ℓ ^ 2 = -(ℓ : ℂ) := by
  rw [sqrtNeg, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

lemma sqrtNeg_eq_pm (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ % 4 = 3) :
    sqrtNeg ℓ = gaussL ℓ ∨ sqrtNeg ℓ = -gaussL ℓ := by
  have h : (sqrtNeg ℓ - gaussL ℓ) * (sqrtNeg ℓ + gaussL ℓ) = 0 := by
    have := sqrtNeg_sq ℓ; have := gaussL_sq ℓ hℓ; linear_combination (by assumption : sqrtNeg ℓ ^ 2 = _) - gaussL_sq ℓ hℓ
  rcases mul_eq_zero.mp h with h | h
  · left; linear_combination h
  · right; linear_combination h

lemma sqrtNeg_mem (ℓ k : ℕ) [Fact ℓ.Prime] (hℓ : ℓ % 4 = 3) (hkℓ : auxLevel q d e = k * ℓ) :
    sqrtNeg ℓ ∈ cycL q d e := by
  rcases sqrtNeg_eq_pm ℓ hℓ with h | h <;> rw [h]
  · exact gaussL_mem q d e ℓ k hkℓ
  · exact neg_mem (gaussL_mem q d e ℓ k hkℓ)


lemma coe_zetaL_pow (n : ℕ) : ((zetaL q d e ^ n : cycL q d e) : ℂ) = zetaN q d e ^ n := by
  simp [zetaL]

lemma act_zetaL_pow (t : (ZMod (auxLevel q d e))ˣ) (n : ℕ) :
    (((autE q d e).symm t (zetaL q d e ^ n) : cycL q d e) : ℂ) =
      zetaN q d e ^ (n * (t : ZMod (auxLevel q d e)).val) := by
  rw [map_pow, autE_symm_zetaL, ← pow_mul, coe_zetaL_pow, mul_comm]

lemma act_zetaM (t : (ZMod (auxLevel q d e))ˣ) :
    (((autE q d e).symm t ⟨zetaM e + (zetaM e)⁻¹, zetaM_add_inv_mem q d e⟩ : cycL q d e) : ℂ) =
      zetaM e ^ (t : ZMod (auxLevel q d e)).val + (zetaM e ^ (t : ZMod (auxLevel q d e)).val)⁻¹ := by
  have h : (⟨zetaM e + (zetaM e)⁻¹, zetaM_add_inv_mem q d e⟩ : cycL q d e) =
      zetaL q d e ^ (q * d) + (zetaL q d e ^ (q * d))⁻¹ := by
    apply Subtype.ext
    simp [zetaL, zetaM_eq q d e]
  rw [h, map_add, map_inv₀]
  push_cast
  rw [act_zetaL_pow, zetaM_eq q d e, ← pow_mul]

lemma act_gaussL (ℓ k : ℕ) [Fact ℓ.Prime] (hkℓ : auxLevel q d e = k * ℓ)
    (t : (ZMod (auxLevel q d e))ˣ) :
    (((autE q d e).symm t ⟨gaussL ℓ, gaussL_mem q d e ℓ k hkℓ⟩ : cycL q d e) : ℂ) =
      chiNeg ℓ (ZMod.unitsMap (Dvd.intro_left k hkℓ.symm) t : (ZMod ℓ)ˣ) * gaussL ℓ := by
  set u := ZMod.unitsMap (Dvd.intro_left k hkℓ.symm) t
  have hrep : (⟨gaussL ℓ, gaussL_mem q d e ℓ k hkℓ⟩ : cycL q d e) =
      ∑ x : ZMod ℓ, ((quadraticChar (ZMod ℓ) x : ℤ) : cycL q d e) * zetaL q d e ^ (k * x.val) := by
    apply Subtype.ext
    show gaussL ℓ = _
    rw [gaussL_eq q d e ℓ k hkℓ]
    push_cast
    simp [zetaL]
  have hact : (((autE q d e).symm t ⟨gaussL ℓ, gaussL_mem q d e ℓ k hkℓ⟩ : cycL q d e) : ℂ) =
      gaussSum (chiNeg ℓ) ((ZMod.stdAddChar (N := ℓ)).mulShift (u : ZMod ℓ)) := by
    rw [hrep, map_sum]
    push_cast
    unfold gaussSum
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, map_intCast]
    push_cast
    rw [act_zetaL_pow, chiNeg_apply, AddChar.mulShift_apply, ZMod.stdAddChar_apply,
      ZMod.toCircle_apply, ← zetaN_pow_eq_exp q d e hkℓ (Fact.out : ℓ.Prime).ne_zero]
    congr 1
    apply pow_congr_mod (zetaN_prim q d e).pow_eq_one
    have key : k * x.val * (t : ZMod (auxLevel q d e)).val ≡ k * ((u : ZMod ℓ) * x).val
        [MOD k * ℓ] := by
      rw [mul_assoc]
      apply Nat.ModEq.mul_left'
      rw [ZMod.val_mul, units_val_cast]
      unfold Nat.ModEq
      rw [Nat.mod_mod, Nat.mul_mod ((t : ZMod (auxLevel q d e)).val % ℓ), Nat.mod_mod,
        ← Nat.mul_mod, mul_comm]
    unfold Nat.ModEq at key ⊢
    rw [← hkℓ] at key
    exact key
  have hms := gaussSum_mulShift (chiNeg ℓ) (ZMod.stdAddChar (N := ℓ)) u
  have hsq : chiNeg ℓ (u : ZMod ℓ) * chiNeg ℓ (u : ZMod ℓ) = 1 := by
    rw [chiNeg_apply, ← Int.cast_mul, ← sq, quadraticChar_sq_one u.ne_zero]; simp
  rw [hact]
  change _ = _ * gaussSum (chiNeg ℓ) _
  rw [← hms, ← mul_assoc, hsq, one_mul]


lemma algHom_ext_adjoin {S : Set ℂ} (φ₁ φ₂ : IntermediateField.adjoin ℚ S →ₐ[ℚ] ℂ)
    (h : ∀ x (hx : x ∈ S), φ₁ ⟨x, IntermediateField.subset_adjoin ℚ S hx⟩ =
      φ₂ ⟨x, IntermediateField.subset_adjoin ℚ S hx⟩) : φ₁ = φ₂ := by
  ext ⟨x, hx⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r =>
      have e : (⟨algebraMap ℚ ℂ r, IntermediateField.algebraMap_mem _ r⟩ :
          IntermediateField.adjoin ℚ S) = algebraMap ℚ _ r := Subtype.ext rfl
      rw [e, AlgHom.commutes, AlgHom.commutes]
  | add x y hx hy h1 h2 =>
      have e : (⟨x + y, add_mem hx hy⟩ : IntermediateField.adjoin ℚ S) = ⟨x, hx⟩ + ⟨y, hy⟩ :=
        Subtype.ext rfl
      rw [e, map_add, map_add, h1, h2]
  | inv x hx h1 =>
      have e : (⟨x⁻¹, inv_mem hx⟩ : IntermediateField.adjoin ℚ S) = (⟨x, hx⟩)⁻¹ := Subtype.ext rfl
      rw [e, map_inv₀, map_inv₀, h1]
  | mul x y hx hy h1 h2 =>
      have e : (⟨x * y, mul_mem hx hy⟩ : IntermediateField.adjoin ℚ S) = ⟨x, hx⟩ * ⟨y, hy⟩ :=
        Subtype.ext rfl
      rw [e, map_mul, map_mul, h1, h2]

variable {q d} in
lemma AuxPrimes.d_mod4 (h : AuxPrimes q d) : d % 4 = 3 := by have := h.d_mod; omega
variable {q d} in
lemma AuxPrimes.q_mod4 (h : AuxPrimes q d) : q % 4 = 3 := by have := h.q_mod; omega

lemma hkd : auxLevel q d e = (levelM e * q) * d := rfl
lemma hkq : auxLevel q d e = (levelM e * d) * q := by simp only [auxLevel]; ring

lemma auxField_le (h : AuxPrimes q d) : auxField q d e ≤ cycL q d e := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact zetaM_add_inv_mem q d e
  · exact sqrtNeg_mem q d e d _ h.d_mod4 (hkd q d e)
  · exact sqrtNeg_mem q d e q _ h.q_mod4 (hkq q d e)

lemma act_sqrtNeg (ℓ k : ℕ) [Fact ℓ.Prime] (hℓ : ℓ % 4 = 3) (hkℓ : auxLevel q d e = k * ℓ)
    (t : (ZMod (auxLevel q d e))ˣ) (hs : sqrtNeg ℓ ∈ cycL q d e) :
    (((autE q d e).symm t ⟨sqrtNeg ℓ, hs⟩ : cycL q d e) : ℂ) =
      chiNeg ℓ (ZMod.unitsMap (Dvd.intro_left k hkℓ.symm) t : (ZMod ℓ)ˣ) * sqrtNeg ℓ := by
  have hg := act_gaussL q d e ℓ k hkℓ t
  rcases sqrtNeg_eq_pm ℓ hℓ with h | h
  · have : (⟨sqrtNeg ℓ, hs⟩ : cycL q d e) = ⟨gaussL ℓ, gaussL_mem q d e ℓ k hkℓ⟩ :=
      Subtype.ext h
    rw [this, hg, h]
  · have : (⟨sqrtNeg ℓ, hs⟩ : cycL q d e) = -⟨gaussL ℓ, gaussL_mem q d e ℓ k hkℓ⟩ :=
      Subtype.ext h
    rw [this, map_neg]
    push_cast
    rw [hg, h]; ring


/-- `E` as an intermediate field of `ℚ(ζ_N)`. -/
def auxFieldL (h : AuxPrimes q d) : IntermediateField ℚ (cycL q d e) :=
  IntermediateField.restrict (auxField_le q d e h)

lemma galL_comm (σ τ : cycL q d e ≃ₐ[ℚ] cycL q d e) : σ * τ = τ * σ :=
  (autE q d e).injective (by rw [map_mul, map_mul, mul_comm])

instance auxFieldL_normal (h : AuxPrimes q d) : Normal ℚ (auxFieldL q d e h) := by
  have hfix := IsGalois.fixedField_fixingSubgroup (auxFieldL q d e h)
  have hn : (IntermediateField.fixingSubgroup (auxFieldL q d e h)).Normal :=
    ⟨fun n hn g => by rwa [galL_comm q d e g n, mul_inv_cancel_right]⟩
  have := IsGalois.of_fixedField_normal_subgroup
    (IntermediateField.fixingSubgroup (auxFieldL q d e h))
  have : IsGalois ℚ (auxFieldL q d e h) :=
    IsGalois.of_algEquiv (IntermediateField.equivOfEq hfix)
  infer_instance

/-- `a ↦ σ_a|_E`. -/
def phiHom (h : AuxPrimes q d) :
    (ZMod (auxLevel q d e))ˣ →* (auxFieldL q d e h ≃ₐ[ℚ] auxFieldL q d e h) :=
  (AlgEquiv.restrictNormalHom (auxFieldL q d e h)).comp (autE q d e).symm.toMonoidHom

lemma phiHom_surjective (h : AuxPrimes q d) : Function.Surjective (phiHom q d e h) := by
  intro x
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := auxFieldL q d e h)
    (cycL q d e) x
  refine ⟨autE q d e σ, ?_⟩
  rw [phiHom, MonoidHom.comp_apply]
  simpa using hσ

/-- `σ_a` on `E`, as a map to `ℂ`. -/
def rho (h : AuxPrimes q d) (t : (ZMod (auxLevel q d e))ˣ) : auxField q d e →ₐ[ℚ] ℂ :=
  (cycL q d e).val.comp
    (((autE q d e).symm t).toAlgHom.comp (IntermediateField.inclusion (auxField_le q d e h)))

lemma rho_apply (h : AuxPrimes q d) (t : (ZMod (auxLevel q d e))ˣ) (x : auxField q d e) :
    rho q d e h t x = (((autE q d e).symm t ⟨x, auxField_le q d e h x.2⟩ : cycL q d e) : ℂ) := rfl

lemma phiHom_apply_coe (h : AuxPrimes q d) (t : (ZMod (auxLevel q d e))ˣ)
    (y : auxFieldL q d e h) :
    ((phiHom q d e h t y : auxFieldL q d e h) : cycL q d e) = (autE q d e).symm t (y : cycL q d e) :=
  AlgEquiv.restrictNormalHom_apply _ _ _

lemma phiHom_eq_one_iff (h : AuxPrimes q d) (t : (ZMod (auxLevel q d e))ˣ) :
    phiHom q d e h t = 1 ↔ rho q d e h t = (auxField q d e).val := by
  constructor
  · intro h1
    ext x
    rw [rho_apply]
    have hy : (⟨x, auxField_le q d e h x.2⟩ : cycL q d e) ∈ auxFieldL q d e h :=
      (IntermediateField.mem_restrict (auxField_le q d e h) _).mpr x.2
    have := congrArg (fun φ : auxFieldL q d e h ≃ₐ[ℚ] auxFieldL q d e h =>
      (((φ ⟨_, hy⟩ : auxFieldL q d e h) : cycL q d e) : ℂ)) h1
    simp only [phiHom_apply_coe, AlgEquiv.one_apply] at this
    exact this
  · intro h2
    ext y
    have hx : ((y : cycL q d e) : ℂ) ∈ auxField q d e :=
      (IntermediateField.mem_restrict (auxField_le q d e h) _).mp y.2
    have := congrArg (fun φ : auxField q d e →ₐ[ℚ] ℂ => φ ⟨_, hx⟩) h2
    simp only [rho_apply, IntermediateField.coe_val] at this
    rw [phiHom_apply_coe, AlgEquiv.one_apply]
    exact this


lemma rho_zeta (h : AuxPrimes q d) (t : (ZMod (auxLevel q d e))ˣ)
    (hm : zetaM e + (zetaM e)⁻¹ ∈ auxField q d e) :
    rho q d e h t ⟨_, hm⟩ = zetaM e ^ (t : ZMod (auxLevel q d e)).val +
      (zetaM e ^ (t : ZMod (auxLevel q d e)).val)⁻¹ :=
  act_zetaM q d e t

lemma rho_sqrt_d (h : AuxPrimes q d) (t : (ZMod (auxLevel q d e))ˣ)
    (hm : sqrtNeg d ∈ auxField q d e) :
    rho q d e h t ⟨_, hm⟩ =
      chiNeg d (ZMod.unitsMap (dvd_mul_left d (levelM e * q)) t : (ZMod d)ˣ) * sqrtNeg d :=
  act_sqrtNeg q d e d _ h.d_mod4 (hkd q d e) t _

lemma rho_sqrt_q (h : AuxPrimes q d) (t : (ZMod (auxLevel q d e))ˣ)
    (hm : sqrtNeg q ∈ auxField q d e) :
    rho q d e h t ⟨_, hm⟩ =
      chiNeg q (ZMod.unitsMap (Dvd.dvd.mul_right (dvd_mul_left q (levelM e)) d) t : (ZMod q)ˣ) *
        sqrtNeg q :=
  act_sqrtNeg q d e q _ h.q_mod4 (hkq q d e) t _

lemma mem_auxField_gen1 : zetaM e + (zetaM e)⁻¹ ∈ auxField q d e :=
  IntermediateField.subset_adjoin ℚ _ (by simp)
lemma mem_auxField_gen2 : sqrtNeg d ∈ auxField q d e :=
  IntermediateField.subset_adjoin ℚ _ (by simp)
lemma mem_auxField_gen3 : sqrtNeg q ∈ auxField q d e :=
  IntermediateField.subset_adjoin ℚ _ (by simp)

lemma sqrtNeg_ne_zero (ℓ : ℕ) [Fact ℓ.Prime] : sqrtNeg ℓ ≠ 0 := by
  intro h0
  have := sqrtNeg_sq ℓ
  have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  rw [h0, zero_pow two_ne_zero, eq_comm, neg_eq_zero] at this
  exact hℓ this

/-- Two `ℚ`-algebra maps `E → ℂ` agree once they agree on the three generators. -/
lemma auxField_hom_ext (φ₁ φ₂ : auxField q d e →ₐ[ℚ] ℂ)
    (h1 : φ₁ ⟨_, mem_auxField_gen1 q d e⟩ = φ₂ ⟨_, mem_auxField_gen1 q d e⟩)
    (h2 : φ₁ ⟨_, mem_auxField_gen2 q d e⟩ = φ₂ ⟨_, mem_auxField_gen2 q d e⟩)
    (h3 : φ₁ ⟨_, mem_auxField_gen3 q d e⟩ = φ₂ ⟨_, mem_auxField_gen3 q d e⟩) : φ₁ = φ₂ := by
  apply algHom_ext_adjoin (S := {zetaM e + (zetaM e)⁻¹, sqrtNeg d, sqrtNeg q})
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

lemma rho_eq_val_iff (h : AuxPrimes q d) (t : (ZMod (auxLevel q d e))ˣ) :
    rho q d e h t = (auxField q d e).val ↔
      (zetaM e ^ (t : ZMod (auxLevel q d e)).val + (zetaM e ^ (t : ZMod (auxLevel q d e)).val)⁻¹ =
          zetaM e + (zetaM e)⁻¹ ∧
        chiNeg d (ZMod.unitsMap (dvd_mul_left d (levelM e * q)) t : (ZMod d)ˣ) = 1 ∧
        chiNeg q (ZMod.unitsMap (Dvd.dvd.mul_right (dvd_mul_left q (levelM e)) d) t :
          (ZMod q)ˣ) = 1) := by
  have nd := sqrtNeg_ne_zero d
  have nq := sqrtNeg_ne_zero q
  constructor
  · intro hr
    have e1 := congrArg (fun φ : auxField q d e →ₐ[ℚ] ℂ => φ ⟨_, mem_auxField_gen1 q d e⟩) hr
    have e2 := congrArg (fun φ : auxField q d e →ₐ[ℚ] ℂ => φ ⟨_, mem_auxField_gen2 q d e⟩) hr
    have e3 := congrArg (fun φ : auxField q d e →ₐ[ℚ] ℂ => φ ⟨_, mem_auxField_gen3 q d e⟩) hr
    simp only [rho_zeta, rho_sqrt_d, rho_sqrt_q, IntermediateField.coe_val] at e1 e2 e3
    exact ⟨e1, (mul_eq_right₀ nd).mp e2, (mul_eq_right₀ nq).mp e3⟩
  · rintro ⟨c1, c2, c3⟩
    apply auxField_hom_ext
    · rw [rho_zeta, c1]; rfl
    · rw [rho_sqrt_d, c2, one_mul]; rfl
    · rw [rho_sqrt_q, c3, one_mul]; rfl

end Galois

lemma zpow_eq_zpow_iff_of_prim {w : ℂ} {M : ℕ} (hM : M ≠ 0) (hw : IsPrimitiveRoot w M) (a b : ℤ) :
    w ^ a = w ^ b ↔ (a : ZMod M) = b := by
  have hw0 : w ≠ 0 := hw.ne_zero hM
  rw [← sub_eq_zero (a := (a : ZMod M)), ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← hw.zpow_eq_one_iff_dvd, zpow_sub₀ hw0, div_eq_one_iff_eq (zpow_ne_zero _ hw0)]

lemma zetaM_prim (e : ℕ) : IsPrimitiveRoot (zetaM e) (levelM e) :=
  Complex.isPrimitiveRoot_exp _ (by simp [levelM])

lemma zetaM_pow_iff (e s : ℕ) :
    zetaM e ^ s + (zetaM e ^ s)⁻¹ = zetaM e + (zetaM e)⁻¹ ↔
      ((s : ZMod (levelM e)) = 1 ∨ (s : ZMod (levelM e)) = -1) := by
  have hM : levelM e ≠ 0 := by simp [levelM]
  have hw := zetaM_prim e
  set w := zetaM e
  have hw0 : w ≠ 0 := hw.ne_zero hM
  have hs1 : w ^ s = w ↔ (s : ZMod (levelM e)) = 1 := by
    have := zpow_eq_zpow_iff_of_prim hM hw (s : ℤ) 1
    simpa using this
  have hs2 : w ^ s = w⁻¹ ↔ (s : ZMod (levelM e)) = -1 := by
    have := zpow_eq_zpow_iff_of_prim hM hw (s : ℤ) (-1)
    simpa using this
  rw [← hs1, ← hs2]
  constructor
  · intro hsum
    have hu : w ^ s * (w ^ s)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hw0)
    have hv : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
    have hprod : (w ^ s - w) * (w ^ s - w⁻¹) = 0 := by
      linear_combination (w ^ s) * hsum + hv - hu
    rcases mul_eq_zero.mp hprod with h | h
    · left; linear_combination h
    · right; linear_combination h
  · rintro (h | h)
    · rw [h]
    · rw [h, inv_inv, add_comm]

lemma auxH_mk_eq_one_iff (e : ℕ) (u : (ZMod (levelM e))ˣ) :
    (QuotientGroup.mk u : AuxH e) = 1 ↔
      ((u : ZMod (levelM e)) = 1 ∨ (u : ZMod (levelM e)) = -1) := by
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; simp [← two_mul, zpow_mul]
    · right; simp [zpow_add, zpow_mul]
  · rintro (h | h)
    · exact ⟨0, by ext; simp [h]⟩
    · exact ⟨1, by ext; simp [h]⟩

lemma coordSign_eq_one_iff (i : Multiplicative (ZMod 2)) : coordSign i = 1 ↔ i = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j : ZMod 2, Multiplicative.ofAdd j = i := ⟨Multiplicative.toAdd i, rfl⟩
  have hj : j = 0 ∨ j = 1 := by
    fin_cases j
    · left; rfl
    · right; rfl
  have h0 : ZMod.val (0 : ZMod 2) = 0 := rfl
  have h1 : ZMod.val (1 : ZMod 2) = 1 := rfl
  rcases hj with rfl | rfl
  · exact iff_of_true (by show (-1 : ℂ) ^ ZMod.val (0 : ZMod 2) = 1; rw [h0, pow_zero]) rfl
  · refine iff_of_false (by show ¬ (-1 : ℂ) ^ ZMod.val (1 : ZMod 2) = 1; rw [h1]; norm_num) ?_
    rw [ofAdd_eq_one]
    exact one_ne_zero

lemma legendreCoord_eq_one_iff (ℓ N : ℕ) [Fact ℓ.Prime] [NeZero N] (h : ℓ ∣ N) (t : (ZMod N)ˣ) :
    legendreCoord ℓ N h t = 1 ↔ chiNeg ℓ (ZMod.unitsMap h t : (ZMod ℓ)ˣ) = 1 := by
  rw [← coordSign_eq_one_iff, coordSign_legendreCoord]

lemma unitsMap_coe_eq_val {M N : ℕ} [NeZero N] (h : M ∣ N) (t : (ZMod N)ˣ) :
    ((ZMod.unitsMap h t : (ZMod M)ˣ) : ZMod M) = (((t : ZMod N).val : ℕ) : ZMod M) := by
  rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply,
    ZMod.cast_eq_val]

section Galois2
set_option linter.unusedSectionVars false
variable (q d e : ℕ) [Fact q.Prime] [Fact d.Prime]

lemma phiHom_eq_one_iff_coord (h : AuxPrimes q d) (t : (ZMod (auxLevel q d e))ˣ) :
    phiHom q d e h t = 1 ↔ coordHom q d e t = 1 := by
  rw [phiHom_eq_one_iff, rho_eq_val_iff, zetaM_pow_iff, ← unitsMap_coe_eq_val
    (Dvd.dvd.mul_right (dvd_mul_right (levelM e) q) d), ← auxH_mk_eq_one_iff,
    ← legendreCoord_eq_one_iff, ← legendreCoord_eq_one_iff]
  simp only [coordHom, MonoidHom.prod_apply, Prod.ext_iff, Prod.fst_one, Prod.snd_one,
    MonoidHom.comp_apply, QuotientGroup.mk'_apply]
  tauto


end Galois2

lemma exists_unit_legendre (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (s : Multiplicative (ZMod 2)) :
    ∃ w : (ZMod ℓ)ˣ, unitsToZModTwo ((quadraticChar (ZMod ℓ)).toUnitHom w) = s := by
  obtain ⟨j, rfl⟩ : ∃ j : ZMod 2, Multiplicative.ofAdd j = s := ⟨Multiplicative.toAdd s, rfl⟩
  have hj : j = 0 ∨ j = 1 := by
    fin_cases j
    · left; rfl
    · right; rfl
  rcases hj with rfl | rfl
  · exact ⟨1, by simp⟩
  · obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod ℓ)
      (by rw [ZMod.ringChar_zmod_n]; exact hℓ)
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    refine ⟨Units.mk0 a ha0, ?_⟩
    have hv : (quadraticChar (ZMod ℓ)).toUnitHom (Units.mk0 a ha0) = -1 := by
      ext; simp [ha]
    rw [hv]
    simp [unitsToZModTwo]

lemma unitsMap_crt_snd {m n : ℕ} [NeZero (m * n)] [NeZero n] (hc : m.Coprime n)
    (y : (ZMod m)ˣ) (w : (ZMod n)ˣ) :
    ZMod.unitsMap (dvd_mul_left n m)
      (Units.map (ZMod.chineseRemainder hc).symm.toRingHom.toMonoidHom
        (MulEquiv.prodUnits.symm (y, w))) = w := by
  ext
  rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply, Units.coe_map]
  have h2 : ∀ z : ZMod (m * n), ((ZMod.chineseRemainder hc) z).2 = z.cast :=
    fun z => by simp [ZMod.chineseRemainder]
  rw [← h2]
  show ((ZMod.chineseRemainder hc) ((ZMod.chineseRemainder hc).symm
    (↑(MulEquiv.prodUnits.symm (y, w)) : ZMod m × ZMod n))).2 = ↑w
  rw [RingEquiv.apply_symm_apply]
  rfl

lemma unitsMap_crt_fst {m n : ℕ} [NeZero (m * n)] [NeZero m] (hc : m.Coprime n)
    (y : (ZMod m)ˣ) (w : (ZMod n)ˣ) :
    ZMod.unitsMap (dvd_mul_right m n)
      (Units.map (ZMod.chineseRemainder hc).symm.toRingHom.toMonoidHom
        (MulEquiv.prodUnits.symm (y, w))) = y := by
  ext
  rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply, Units.coe_map]
  have h2 : ∀ z : ZMod (m * n), ((ZMod.chineseRemainder hc) z).1 = z.cast :=
    fun z => by simp [ZMod.chineseRemainder]
  rw [← h2]
  show ((ZMod.chineseRemainder hc) ((ZMod.chineseRemainder hc).symm
    (↑(MulEquiv.prodUnits.symm (y, w)) : ZMod m × ZMod n))).1 = ↑y
  rw [RingEquiv.apply_symm_apply]
  rfl

section Galois3
set_option linter.unusedSectionVars false
variable (q d e : ℕ) [Fact q.Prime] [Fact d.Prime]

lemma coordHom_surjective (h : AuxPrimes q d) : Function.Surjective (coordHom q d e) := by
  rintro ⟨s1, s2, hc⟩
  have hq2 : q ≠ 2 := by have := h.q_mod; omega
  have hd2 : d ≠ 2 := by have := h.d_mod; omega
  obtain ⟨u0, rfl⟩ := QuotientGroup.mk_surjective hc
  obtain ⟨w, hw⟩ := exists_unit_legendre d hd2 s1
  obtain ⟨v, hv⟩ := exists_unit_legendre q hq2 s2
  have hpq : q.Prime := Fact.out
  have hpd : d.Prime := Fact.out
  have hc1 : (levelM e).Coprime q := by
    have : levelM e = 2 ^ (e + 2) := by rw [levelM, pow_add]; ring
    rw [this]
    exact Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hpq).mpr (Ne.symm hq2))
  have hc2 : (levelM e * q).Coprime d := by
    apply Nat.coprime_mul_iff_left.mpr
    refine ⟨?_, ?_⟩
    · have : levelM e = 2 ^ (e + 2) := by rw [levelM, pow_add]; ring
      rw [this]
      exact Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hpd).mpr (Ne.symm hd2))
    · exact (Nat.coprime_primes hpq hpd).mpr h.ne
  have : NeZero (levelM e) := ⟨by simp [levelM]⟩
  have : NeZero (levelM e * q) := ⟨Nat.mul_ne_zero (NeZero.ne _) hpq.ne_zero⟩
  have : NeZero q := ⟨hpq.ne_zero⟩
  have : NeZero d := ⟨hpd.ne_zero⟩
  set y : (ZMod (levelM e * q))ˣ := Units.map (ZMod.chineseRemainder hc1).symm.toRingHom.toMonoidHom
    (MulEquiv.prodUnits.symm (u0, v)) with hy
  set x : (ZMod (auxLevel q d e))ˣ :=
    Units.map (ZMod.chineseRemainder hc2).symm.toRingHom.toMonoidHom
      (MulEquiv.prodUnits.symm (y, w)) with hx
  have hxd : ZMod.unitsMap (dvd_mul_left d (levelM e * q)) x = w := unitsMap_crt_snd hc2 y w
  have hxy : ZMod.unitsMap (dvd_mul_right (levelM e * q) d) x = y := unitsMap_crt_fst hc2 y w
  have hyq : ZMod.unitsMap (dvd_mul_left q (levelM e)) y = v := unitsMap_crt_snd hc1 u0 v
  have hyM : ZMod.unitsMap (dvd_mul_right (levelM e) q) y = u0 := unitsMap_crt_fst hc1 u0 v
  have hxq : ZMod.unitsMap (Dvd.dvd.mul_right (dvd_mul_left q (levelM e)) d) x = v := by
    rw [← ZMod.unitsMap_comp (dvd_mul_left q (levelM e)) (dvd_mul_right (levelM e * q) d),
      MonoidHom.comp_apply, hxy, hyq]
  have hxM : ZMod.unitsMap (Dvd.dvd.mul_right (dvd_mul_right (levelM e) q) d) x = u0 := by
    rw [← ZMod.unitsMap_comp (dvd_mul_right (levelM e) q) (dvd_mul_right (levelM e * q) d),
      MonoidHom.comp_apply, hxy, hyM]
  refine ⟨x, ?_⟩
  simp only [coordHom, MonoidHom.prod_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    legendreCoord]
  rw [hxd, hxq, hxM, hw, hv]


lemma ker_coord_eq (h : AuxPrimes q d) : (coordHom q d e).ker = (phiHom q d e h).ker := by
  ext t
  simp only [MonoidHom.mem_ker, phiHom_eq_one_iff_coord]

/-- `(ℤ/Nℤ)ˣ / ker ≃ 𝒢`. -/
def coordQuot (h : AuxPrimes q d) :
    (ZMod (auxLevel q d e))ˣ ⧸ (coordHom q d e).ker ≃* AuxGal e :=
  @QuotientGroup.quotientKerEquivOfSurjective _ _ (AuxGal e) (inferInstance : Group (AuxGal e))
    (coordHom q d e) (coordHom_surjective q d e h)

/-- The isomorphism `𝒢 ≃ Gal(E/ℚ)` of `prop:aux-field`. -/
def galEquivAux (h : AuxPrimes q d) : AuxGal e ≃* (auxField q d e ≃ₐ[ℚ] auxField q d e) :=
  (coordQuot q d e h).symm.trans
  ((QuotientGroup.quotientMulEquivOfEq (ker_coord_eq q d e h)).trans
  ((QuotientGroup.quotientKerEquivOfSurjective (phiHom q d e h) (phiHom_surjective q d e h)).trans
    (AlgEquiv.autCongr (IntermediateField.restrictAlgEquiv (auxField_le q d e h))).symm))

lemma galEquivAux_coord (h : AuxPrimes q d) (t : (ZMod (auxLevel q d e))ˣ) (x : auxField q d e) :
    ((galEquivAux q d e h (coordHom q d e t) x : auxField q d e) : ℂ) = rho q d e h t x := by
  have h1 : (coordQuot q d e h).symm (coordHom q d e t) = QuotientGroup.mk t := by
    rw [MulEquiv.symm_apply_eq]; rfl
  set f := IntermediateField.restrictAlgEquiv (auxField_le q d e h)
  have hf : ∀ z : auxFieldL q d e h, (((f.symm z : auxField q d e)) : ℂ) =
      ((z : cycL q d e) : ℂ) := by
    intro z
    have := congrArg (fun w : auxFieldL q d e h => ((w : cycL q d e) : ℂ)) (f.apply_symm_apply z)
    exact this
  simp only [galEquivAux, MulEquiv.trans_apply, h1]
  change ((f.symm (phiHom q d e h t (f x)) : auxField q d e) : ℂ) = _
  rw [hf]
  exact congrArg (fun z : cycL q d e => (z : ℂ)) (phiHom_apply_coe q d e h t (f x))


lemma galEquivAux_sqrt_d (h : AuxPrimes q d) (g : AuxGal e) (x : auxField q d e)
    (hx : (x : ℂ) = sqrtNeg d) :
    ((galEquivAux q d e h g x : auxField q d e) : ℂ) = coordSign g.1 * sqrtNeg d := by
  obtain ⟨t, rfl⟩ := coordHom_surjective q d e h g
  have hx' : x = ⟨_, mem_auxField_gen2 q d e⟩ := Subtype.ext hx
  rw [galEquivAux_coord, hx', rho_sqrt_d]
  congr 1
  exact (coordSign_legendreCoord d _ _ t).symm

lemma galEquivAux_sqrt_q (h : AuxPrimes q d) (g : AuxGal e) (x : auxField q d e)
    (hx : (x : ℂ) = sqrtNeg q) :
    ((galEquivAux q d e h g x : auxField q d e) : ℂ) = coordSign g.2.1 * sqrtNeg q := by
  obtain ⟨t, rfl⟩ := coordHom_surjective q d e h g
  have hx' : x = ⟨_, mem_auxField_gen3 q d e⟩ := Subtype.ext hx
  rw [galEquivAux_coord, hx', rho_sqrt_q]
  congr 1
  exact (coordSign_legendreCoord q _ _ t).symm

end Galois3

lemma auxH_mk_eq_iff (e : ℕ) (u a : (ZMod (levelM e))ˣ) :
    (QuotientGroup.mk u : AuxH e) = QuotientGroup.mk a ↔
      ((a : ZMod (levelM e)) = u ∨ (a : ZMod (levelM e)) = -u) := by
  rw [QuotientGroup.eq, ← QuotientGroup.eq_one_iff (N := Subgroup.zpowers (-1 : (ZMod (levelM e))ˣ))
    (u⁻¹ * a), auxH_mk_eq_one_iff]
  simp only [Units.val_mul]
  constructor
  · rintro (h | h)
    · left
      have := congrArg (fun z => (u : ZMod (levelM e)) * z) h
      simpa [← mul_assoc] using this
    · right
      have := congrArg (fun z => (u : ZMod (levelM e)) * z) h
      simpa [← mul_assoc] using this
  · rintro (h | h)
    · left; rw [h]; simp
    · right; rw [h]; simp

lemma zetaM_pow_val (e : ℕ) (a : ZMod (levelM e)) (s : ℕ) (hs : a = (s : ZMod (levelM e))) :
    zetaM e ^ a.val = zetaM e ^ s := by
  have hM : levelM e ≠ 0 := by simp [levelM]
  have : NeZero (levelM e) := ⟨hM⟩
  have := (zpow_eq_zpow_iff_of_prim hM (zetaM_prim e) (a.val : ℤ) (s : ℤ)).mpr
    (by push_cast; rw [ZMod.natCast_zmod_val]; exact hs)
  simpa only [zpow_natCast] using this

lemma zetaM_pow_val_neg (e : ℕ) (a : ZMod (levelM e)) (s : ℕ) (hs : a = -(s : ZMod (levelM e))) :
    zetaM e ^ a.val = (zetaM e ^ s)⁻¹ := by
  have hM : levelM e ≠ 0 := by simp [levelM]
  have : NeZero (levelM e) := ⟨hM⟩
  have := (zpow_eq_zpow_iff_of_prim hM (zetaM_prim e) (a.val : ℤ) (-(s : ℤ))).mpr
    (by push_cast; rw [ZMod.natCast_zmod_val]; exact hs)
  simpa only [zpow_natCast, zpow_neg] using this

section Galois4
set_option linter.unusedSectionVars false
variable (q d e : ℕ) [Fact q.Prime] [Fact d.Prime]

lemma galEquivAux_zeta (h : AuxPrimes q d) (g : AuxGal e) (a : (ZMod (levelM e))ˣ)
    (hg : g.2.2 = QuotientGroup.mk a) (x : auxField q d e)
    (hx : (x : ℂ) = zetaM e + (zetaM e)⁻¹) :
    ((galEquivAux q d e h g x : auxField q d e) : ℂ) =
      zetaM e ^ (a : ZMod (levelM e)).val + (zetaM e ^ (a : ZMod (levelM e)).val)⁻¹ := by
  obtain ⟨t, rfl⟩ := coordHom_surjective q d e h g
  have hx' : x = ⟨_, mem_auxField_gen1 q d e⟩ := Subtype.ext hx
  rw [galEquivAux_coord, hx', rho_zeta]
  set s := (t : ZMod (auxLevel q d e)).val
  have hu : ((ZMod.unitsMap (Dvd.dvd.mul_right (dvd_mul_right (levelM e) q) d) t :
      (ZMod (levelM e))ˣ) : ZMod (levelM e)) = (s : ZMod (levelM e)) := unitsMap_coe_eq_val _ t
  have hg' : (QuotientGroup.mk (ZMod.unitsMap (Dvd.dvd.mul_right (dvd_mul_right (levelM e) q) d) t)
      : AuxH e) = QuotientGroup.mk a := hg
  rcases (auxH_mk_eq_iff e _ a).mp hg' with h1 | h1 <;> rw [hu] at h1
  · rw [zetaM_pow_val e _ s h1]
  · rw [zetaM_pow_val_neg e _ s h1, inv_inv, add_comm]


lemma unitsMap_neg_one_coe {M N : ℕ} [NeZero N] (hM : M ∣ N) :
    ((ZMod.unitsMap hM (-1) : (ZMod M)ˣ) : ZMod M) = -1 := by
  rw [ZMod.unitsMap_def, Units.coe_map, Units.val_neg, Units.val_one, MonoidHom.coe_ofClass,
    map_neg, map_one]

lemma coordHom_neg_one (h : AuxPrimes q d) :
    coordHom q d e (-1) = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, 1) := by
  have key : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ % 4 = 3) (hd : ℓ ∣ auxLevel q d e),
      legendreCoord ℓ _ hd (-1) = Multiplicative.ofAdd 1 := by
    intro ℓ _ hℓ hd
    have hs : coordSign (legendreCoord ℓ _ hd (-1)) = -1 := by
      have h2 : ℓ ≠ 2 := by rintro rfl; norm_num at hℓ
      rw [coordSign_legendreCoord, unitsMap_neg_one_coe, chiNeg_apply, quadraticChar_neg_one
        (by rw [ZMod.ringChar_zmod_n]; exact h2), ZMod.card, ZMod.χ₄_nat_three_mod_four hℓ]
      simp
    obtain ⟨j, hj⟩ : ∃ j : ZMod 2, Multiplicative.ofAdd j = legendreCoord ℓ _ hd (-1) :=
      ⟨Multiplicative.toAdd _, rfl⟩
    rw [← hj] at hs ⊢
    have hj2 : j = 0 ∨ j = 1 := by
      fin_cases j
      · left; rfl
      · right; rfl
    rcases hj2 with rfl | rfl
    · have h0 : ZMod.val (0 : ZMod 2) = 0 := rfl
      exfalso
      change (-1 : ℂ) ^ ZMod.val (0 : ZMod 2) = -1 at hs
      rw [h0] at hs; norm_num at hs
    · rfl
  simp only [coordHom, MonoidHom.prod_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
  refine Prod.ext (key d h.d_mod4 _) (Prod.ext (key q h.q_mod4 _) ?_)
  exact (auxH_mk_eq_one_iff e _).mpr (Or.inr (unitsMap_neg_one_coe _))

lemma conj_zetaM : starRingEnd ℂ (zetaM e) = (zetaM e)⁻¹ := by
  have hM : levelM e ≠ 0 := by simp [levelM]
  have hn : ‖zetaM e‖ = 1 := (zetaM_prim e).norm'_eq_one hM
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
  simp

lemma conj_sqrtNeg (ℓ : ℕ) : starRingEnd ℂ (sqrtNeg ℓ) = -sqrtNeg ℓ := by
  simp [sqrtNeg, Complex.conj_ofReal]

/-- Complex conjugation, as a `ℚ`-algebra map `E → ℂ`. -/
def conjE : auxField q d e →ₐ[ℚ] ℂ :=
  ((Complex.conjAe.toAlgHom.restrictScalars ℚ)).comp (auxField q d e).val

lemma rho_neg_one (h : AuxPrimes q d) : rho q d e h (-1) = conjE q d e := by
  have hM : levelM e ≠ 0 := by simp [levelM]
  apply auxField_hom_ext
  · rw [rho_zeta]
    have hs : (((-1 : (ZMod (auxLevel q d e))ˣ) : ZMod (auxLevel q d e)).val : ZMod (levelM e))
        = -1 := by
      rw [← unitsMap_coe_eq_val (Dvd.dvd.mul_right (dvd_mul_right (levelM e) q) d),
        unitsMap_neg_one_coe]
    have := (zpow_eq_zpow_iff_of_prim hM (zetaM_prim e)
      ((((-1 : (ZMod (auxLevel q d e))ˣ) : ZMod (auxLevel q d e)).val : ℕ) : ℤ) (-1)).mpr
        (by push_cast; exact hs)
    simp only [zpow_natCast, zpow_neg, zpow_one] at this
    rw [this, inv_inv]
    simp [conjE, map_add, conj_zetaM, add_comm]
  · rw [rho_sqrt_d, show (ZMod.unitsMap (dvd_mul_left d (levelM e * q)) (-1) : (ZMod d)ˣ) = -1 from
      Units.ext (unitsMap_neg_one_coe _)]
    have h2 : d ≠ 2 := by have := h.d_mod; omega
    rw [Units.val_neg, Units.val_one, chiNeg_apply, quadraticChar_neg_one
      (by rw [ZMod.ringChar_zmod_n]; exact h2), ZMod.card, ZMod.χ₄_nat_three_mod_four h.d_mod4]
    simp [conjE, conj_sqrtNeg]
  · rw [rho_sqrt_q, show (ZMod.unitsMap (Dvd.dvd.mul_right (dvd_mul_left q (levelM e)) d) (-1) :
      (ZMod q)ˣ) = -1 from Units.ext (unitsMap_neg_one_coe _)]
    have h2 : q ≠ 2 := by have := h.q_mod; omega
    rw [Units.val_neg, Units.val_one, chiNeg_apply, quadraticChar_neg_one
      (by rw [ZMod.ringChar_zmod_n]; exact h2), ZMod.card, ZMod.χ₄_nat_three_mod_four h.q_mod4]
    simp [conjE, conj_sqrtNeg]

lemma galEquivAux_conj (h : AuxPrimes q d) (x : auxField q d e) :
    ((galEquivAux q d e h (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, 1) x :
      auxField q d e) : ℂ) = starRingEnd ℂ (x : ℂ) := by
  rw [← coordHom_neg_one q d e h, galEquivAux_coord, rho_neg_one]
  rfl

lemma auxField_finiteDimensional (h : AuxPrimes q d) : FiniteDimensional ℚ (auxField q d e) :=
  LinearEquiv.finiteDimensional
    (IntermediateField.restrictAlgEquiv (auxField_le q d e h)).symm.toLinearEquiv

lemma auxField_isGalois (h : AuxPrimes q d) : IsGalois ℚ (auxField q d e) := by
  have : Normal ℚ (IntermediateField.restrict (auxField_le q d e h)) := auxFieldL_normal q d e h
  have : IsGalois ℚ (IntermediateField.restrict (auxField_le q d e h)) := {}
  exact IsGalois.of_algEquiv (IntermediateField.restrictAlgEquiv (auxField_le q d e h)).symm


end Galois4

lemma not_real_of_sq_neg {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ^ 2 = -(r : ℂ)) :
    starRingEnd ℂ z ≠ z := by
  intro hc
  have him : z.im = 0 := Complex.conj_eq_iff_im.mp hc
  have := congrArg Complex.re hz
  simp [sq, Complex.mul_re, him] at this
  nlinarith [sq_nonneg z.re]

lemma real_of_sq_pos {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ^ 2 = (r : ℂ)) :
    starRingEnd ℂ z = z := by
  have h1 := congrArg Complex.re hz
  have h2 := congrArg Complex.im hz
  simp [sq, Complex.mul_re, Complex.mul_im] at h1 h2
  apply Complex.conj_eq_iff_im.mpr
  rcases mul_eq_zero.mp (show z.re * z.im = 0 by linarith) with h | h
  · rw [h] at h1; nlinarith [sq_nonneg z.im]
  · exact h

lemma real_of_dickson {z : ℂ} {M : ℕ} (hM : M ≠ 0)
    (hz : Polynomial.eval z (Polynomial.dickson 1 (1 : ℂ) M) = 2) : starRingEnd ℂ z = z := by
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (z ^ 2 - 4)
  set w := (z + s) / 2
  set w' := (z - s) / 2
  have hww : w * w' = 1 := by simp only [w, w']; linear_combination (1/4 : ℂ) * hs
  have hsum : w + w' = z := by simp only [w, w']; ring
  have hd := Polynomial.dickson_one_one_eval_add_inv w w' hww M
  rw [hsum, hz] at hd
  have hwM : w ^ M = 1 := by
    have hp : (w ^ M - 1) ^ 2 = 0 := by
      have : w ^ M * w' ^ M = 1 := by rw [← mul_pow, hww, one_pow]
      linear_combination (-(w ^ M)) * hd - this
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hp)
  have hn : ‖w‖ = 1 := norm_eq_one_of_pow_eq_one hwM hM
  have hw0 : w ≠ 0 := by rintro h0; rw [h0, zero_mul] at hww; exact zero_ne_one hww
  have hw' : w' = starRingEnd ℂ w := by
    have hinv : w' = w⁻¹ := (eq_inv_of_mul_eq_one_right hww)
    rw [hinv, Complex.inv_def, Complex.normSq_eq_norm_sq, hn]; simp
  rw [← hsum, hw', map_add, Complex.conj_conj, add_comm]

lemma eval_dickson_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (x : A) (n : ℕ) :
    f (Polynomial.eval x (Polynomial.dickson 1 (1 : A) n)) =
      Polynomial.eval (f x) (Polynomial.dickson 1 (1 : B) n) := by
  rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, Polynomial.map_dickson, map_one]

section CM
set_option linter.unusedSectionVars false
variable (q d e : ℕ) [Fact q.Prime] [Fact d.Prime]

/-- `√-d` as an element of `E`. -/
def alphaE : auxField q d e := ⟨_, mem_auxField_gen2 q d e⟩

lemma alphaE_sq : alphaE q d e ^ 2 = -((d : ℕ) : auxField q d e) := by
  apply Subtype.ext
  push_cast
  exact sqrtNeg_sq d

lemma not_real_alphaE (φ : auxField q d e →+* ℂ) : starRingEnd ℂ (φ (alphaE q d e)) ≠ φ (alphaE q d e) := by
  apply not_real_of_sq_neg (r := d) (Nat.cast_pos.mpr (Fact.out : d.Prime).pos)
  rw [← map_pow, alphaE_sq, map_neg, map_natCast]; rfl

instance auxField_totallyComplex : NumberField.IsTotallyComplex (auxField q d e) where
  isComplex v := by
    rw [NumberField.InfinitePlace.isComplex_iff]
    intro hreal
    have := NumberField.ComplexEmbedding.isReal_iff.mp hreal
    apply not_real_alphaE q d e v.embedding
    have := RingHom.congr_fun this (alphaE q d e)
    simpa [NumberField.ComplexEmbedding.conjugate_coe_eq] using this

lemma sqrt_dq_eq : ((Real.sqrt (d * q) : ℝ) : ℂ) = -(sqrtNeg d * sqrtNeg q) := by
  rw [sqrtNeg, sqrtNeg, Real.sqrt_mul (Nat.cast_nonneg _)]
  push_cast
  ring_nf
  rw [Complex.I_sq]; ring

lemma auxRealField_le : auxRealField q d e ≤ auxField q d e := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact mem_auxField_gen1 q d e
  · rw [show ((Real.sqrt ((d : ℝ) * q) : ℝ) : ℂ) = _ from sqrt_dq_eq q d]
    exact neg_mem (mul_mem (mem_auxField_gen2 q d e) (mem_auxField_gen3 q d e))

lemma mem_maxReal_of_mem (x : auxField q d e) (hx : (x : ℂ) ∈ auxRealField q d e) :
    x ∈ NumberField.maximalRealSubfield (auxField q d e) := by
  have hM : levelM e ≠ 0 := by simp [levelM]
  rw [NumberField.mem_maximalRealSubfield_iff]
  intro φ
  have hle := auxRealField_le q d e
  suffices H : ∀ y (hy : y ∈ auxRealField q d e), star (φ ⟨y, hle hy⟩) = φ ⟨y, hle hy⟩ from H _ hx
  intro y hy
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · apply real_of_dickson hM
      have h2 : Polynomial.eval (⟨zetaM e + (zetaM e)⁻¹, hle (IntermediateField.subset_adjoin ℚ _
          (by simp))⟩ : auxField q d e) (Polynomial.dickson 1 1 (levelM e)) = 2 := by
        apply Subtype.ext
        have := eval_dickson_map (auxField q d e).val.toRingHom
          (⟨zetaM e + (zetaM e)⁻¹, hle (IntermediateField.subset_adjoin ℚ _ (by simp))⟩ :
            auxField q d e) (levelM e)
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_val] at this
        rw [this, Polynomial.dickson_one_one_eval_add_inv _ _
          (mul_inv_cancel₀ ((zetaM_prim e).ne_zero hM)), inv_pow, (zetaM_prim e).pow_eq_one,
          inv_one]
        norm_num
        rfl
      rw [← eval_dickson_map, h2, map_ofNat]
    · have hd0 := (Fact.out : d.Prime).pos
      have hq0 := (Fact.out : q.Prime).pos
      have hpos : (0 : ℝ) < d * q := by positivity
      apply real_of_sq_pos hpos
      rw [← map_pow]
      have : (⟨((Real.sqrt ((d : ℝ) * q) : ℝ) : ℂ), hle (IntermediateField.subset_adjoin ℚ _
          (by simp))⟩ : auxField q d e) ^ 2 =
          (((d * q : ℕ)) : auxField q d e) := by
        apply Subtype.ext
        push_cast
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
        push_cast; rfl
      rw [this, map_natCast]; push_cast; rfl
  | algebraMap r =>
    have e1 : (⟨algebraMap ℚ ℂ r, hle (IntermediateField.algebraMap_mem _ r)⟩ : auxField q d e) =
      algebraMap ℚ _ r := Subtype.ext rfl
    rw [e1]
    have hr : φ (algebraMap ℚ (auxField q d e) r) = (r : ℂ) :=
      eq_ratCast (φ.comp (algebraMap ℚ (auxField q d e))) r
    rw [hr]
    simp
  | add a b ha hb h1 h2 =>
    have e1 : (⟨a + b, hle (add_mem ha hb)⟩ : auxField q d e) = ⟨a, hle ha⟩ + ⟨b, hle hb⟩ :=
      Subtype.ext rfl
    rw [e1, map_add, star_add, h1, h2]
  | inv a ha h1 =>
    have e1 : (⟨a⁻¹, hle (inv_mem ha)⟩ : auxField q d e) = (⟨a, hle ha⟩)⁻¹ := Subtype.ext rfl
    rw [e1, map_inv₀, star_inv₀, h1]
  | mul a b ha hb h1 h2 =>
    have e1 : (⟨a * b, hle (mul_mem ha hb)⟩ : auxField q d e) = ⟨a, hle ha⟩ * ⟨b, hle hb⟩ :=
      Subtype.ext rfl
    rw [e1, map_mul, star_mul', h1, h2]


lemma auxRealField_real (y : ℂ) (hy : y ∈ auxRealField q d e) : starRingEnd ℂ y = y := by
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · rw [map_add, map_inv₀, conj_zetaM, inv_inv, add_comm]
    · exact Complex.conj_ofReal _
  | algebraMap r => simp
  | add a b _ _ h1 h2 => rw [map_add, h1, h2]
  | inv a _ h1 => rw [map_inv₀, h1]
  | mul a b _ _ h1 h2 => rw [map_mul, h1, h2]

lemma re_eq_of_real {u : ℂ} (hu : starRingEnd ℂ u = u) : ((u.re : ℝ) : ℂ) = u :=
  Complex.conj_eq_iff_re.mp hu

/-- The field `{u + v√-d : u, v ∈ K_e(√(dq))}`. -/
def decompField : IntermediateField ℚ ℂ where
  carrier := {z | ∃ u ∈ auxRealField q d e, ∃ v ∈ auxRealField q d e, z = u + v * sqrtNeg d}
  mul_mem' := by
    rintro _ _ ⟨u1, hu1, v1, hv1, rfl⟩ ⟨u2, hu2, v2, hv2, rfl⟩
    refine ⟨u1 * u2 + (-(d : ℂ)) * (v1 * v2), add_mem (mul_mem hu1 hu2)
      (mul_mem (neg_mem (natCast_mem _ _)) (mul_mem hv1 hv2)), u1 * v2 + u2 * v1,
      add_mem (mul_mem hu1 hv2) (mul_mem hu2 hv1), ?_⟩
    linear_combination (v1 * v2) * sqrtNeg_sq d
  one_mem' := ⟨1, one_mem _, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨u1, hu1, v1, hv1, rfl⟩ ⟨u2, hu2, v2, hv2, rfl⟩
    exact ⟨u1 + u2, add_mem hu1 hu2, v1 + v2, add_mem hv1 hv2, by ring⟩
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  algebraMap_mem' r := ⟨algebraMap ℚ ℂ r, IntermediateField.algebraMap_mem _ r, 0, zero_mem _,
    by simp⟩
  inv_mem' := by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    by_cases hz : u + v * sqrtNeg d = 0
    · rw [hz, inv_zero]; exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
    set D := u * u + (d : ℂ) * (v * v) with hDdef
    have hDmem : D ∈ auxRealField q d e :=
      add_mem (mul_mem hu hu) (mul_mem (natCast_mem _ _) (mul_mem hv hv))
    have hD : D ≠ 0 := by
      intro hD0
      have hu' := re_eq_of_real (auxRealField_real q d e u hu)
      have hv' := re_eq_of_real (auxRealField_real q d e v hv)
      have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Fact.out : d.Prime).pos
      set a := u.re
      set b := v.re
      have hre : a * a + d * (b * b) = 0 := by
        have : ((a * a + d * (b * b) : ℝ) : ℂ) = 0 := by
          rw [← hD0, hDdef]; push_cast; rw [hu', hv']
        exact_mod_cast this
      have ha : a * a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
      have hb : b * b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
      apply hz
      rw [← hu', ← hv', mul_self_eq_zero.mp ha, mul_self_eq_zero.mp hb]; simp
    refine ⟨u / D, div_mem hu hDmem, -v / D, div_mem (neg_mem hv) hDmem, ?_⟩
    apply inv_eq_of_mul_eq_one_right
    field_simp
    linear_combination (-(v * v)) * sqrtNeg_sq d

lemma auxField_le_decomp : auxField q d e ≤ decompField q d e := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  have g1 : zetaM e + (zetaM e)⁻¹ ∈ auxRealField q d e := IntermediateField.subset_adjoin ℚ _ (by simp)
  have g2 : ((Real.sqrt ((d : ℝ) * q) : ℝ) : ℂ) ∈ auxRealField q d e :=
    IntermediateField.subset_adjoin ℚ _ (by simp)
  rcases hx with rfl | rfl | rfl
  · exact ⟨_, g1, 0, zero_mem _, by simp⟩
  · exact ⟨0, zero_mem _, 1, one_mem _, by simp⟩
  · refine ⟨0, zero_mem _, ((Real.sqrt ((d : ℝ) * q) : ℝ) : ℂ) / d, div_mem g2 (natCast_mem _ _), ?_⟩
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : d.Prime).ne_zero
    rw [sqrt_dq_eq q d]
    field_simp
    linear_combination (sqrtNeg q) * sqrtNeg_sq d

lemma mem_of_mem_maxReal (x : auxField q d e)
    (hx : x ∈ NumberField.maximalRealSubfield (auxField q d e)) :
    (x : ℂ) ∈ auxRealField q d e := by
  have hreal : starRingEnd ℂ (x : ℂ) = x :=
    (NumberField.mem_maximalRealSubfield_iff x).mp hx (auxField q d e).val.toRingHom
  obtain ⟨u, hu, v, hv, hxuv⟩ := auxField_le_decomp q d e x.2
  rw [hxuv, map_add, map_mul, auxRealField_real q d e u hu, auxRealField_real q d e v hv,
    conj_sqrtNeg] at hreal
  have hv0 : v * sqrtNeg d = 0 := by linear_combination -hreal / 2
  rcases mul_eq_zero.mp hv0 with h0 | h0
  · rw [hxuv, h0, zero_mul, add_zero]; exact hu
  · exact absurd h0 (sqrtNeg_ne_zero d)

lemma maxReal_iff (x : auxField q d e) :
    x ∈ NumberField.maximalRealSubfield (auxField q d e) ↔ (x : ℂ) ∈ auxRealField q d e :=
  ⟨mem_of_mem_maxReal q d e x, mem_maxReal_of_mem q d e x⟩

lemma real_of_mem_maxReal (s : NumberField.maximalRealSubfield (auxField q d e)) :
    starRingEnd ℂ (((s : auxField q d e)) : ℂ) = ((s : auxField q d e) : ℂ) :=
  (NumberField.mem_maximalRealSubfield_iff _).mp s.2 (auxField q d e).val.toRingHom

lemma finrank_maxReal : Module.finrank (NumberField.maximalRealSubfield (auxField q d e))
    (auxField q d e) = 2 := by
  set K := NumberField.maximalRealSubfield (auxField q d e)
  have hli : LinearIndependent K ![(1 : auxField q d e), alphaE q d e] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hc := congrArg (fun z : auxField q d e => (z : ℂ)) hst
    simp only [Algebra.smul_def, mul_one] at hc
    change ((s : auxField q d e) : ℂ) + ((t : auxField q d e) : ℂ) * sqrtNeg d = 0 at hc
    have hc' := congrArg (starRingEnd ℂ) hc
    rw [map_add, map_mul, real_of_mem_maxReal, real_of_mem_maxReal, conj_sqrtNeg, map_zero] at hc'
    have ht : ((t : auxField q d e) : ℂ) * sqrtNeg d = 0 := by linear_combination (hc - hc') / 2
    have ht0 : ((t : auxField q d e) : ℂ) = 0 :=
      (mul_eq_zero.mp ht).resolve_right (sqrtNeg_ne_zero d)
    have hs0 : ((s : auxField q d e) : ℂ) = 0 := by rw [ht0, zero_mul, add_zero] at hc; exact hc
    exact ⟨Subtype.ext (Subtype.ext hs0), Subtype.ext (Subtype.ext ht0)⟩
  have hsp : ⊤ ≤ Submodule.span K (Set.range ![(1 : auxField q d e), alphaE q d e]) := by
    intro y _
    obtain ⟨u, hu, v, hv, hyuv⟩ := auxField_le_decomp q d e y.2
    have hle := auxRealField_le q d e
    let uK : K := ⟨⟨u, hle hu⟩, mem_maxReal_of_mem q d e _ hu⟩
    let vK : K := ⟨⟨v, hle hv⟩, mem_maxReal_of_mem q d e _ hv⟩
    have hy : y = uK • (1 : auxField q d e) + vK • alphaE q d e := by
      apply Subtype.ext
      simp only [Algebra.smul_def, mul_one]
      exact hyuv
    rw [hy]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

instance auxField_isCM : NumberField.IsCMField (auxField q d e) where
  is_quadratic := ⟨finrank_maxReal q d e⟩

end CM
/-- The coordinate description of `Gal(E/ℚ)`: an isomorphism `𝒢 ≃ Gal(E/ℚ)` with the stated
actions on `√-d`, `√-q`, `ζ_M + ζ_M⁻¹`, and with `c` acting as complex conjugation. -/
theorem aux_field_galois (q d e : ℕ) [Fact q.Prime] [Fact d.Prime] (hqd : AuxPrimes q d) :
    ∃ σ : AuxGal e ≃* (auxField q d e ≃ₐ[ℚ] auxField q d e),
      (∀ (g : AuxGal e) (x : auxField q d e), (x : ℂ) = sqrtNeg d →
        ((σ g x : auxField q d e) : ℂ) = coordSign g.1 * sqrtNeg d) ∧
      (∀ (g : AuxGal e) (x : auxField q d e), (x : ℂ) = sqrtNeg q →
        ((σ g x : auxField q d e) : ℂ) = coordSign g.2.1 * sqrtNeg q) ∧
      (∀ (g : AuxGal e) (a : (ZMod (levelM e))ˣ), g.2.2 = QuotientGroup.mk a →
        ∀ x : auxField q d e, (x : ℂ) = zetaM e + (zetaM e)⁻¹ →
          ((σ g x : auxField q d e) : ℂ) =
            zetaM e ^ (a : ZMod (levelM e)).val + (zetaM e ^ (a : ZMod (levelM e)).val)⁻¹) ∧
      (∀ x : auxField q d e,
        ((σ (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, 1) x : auxField q d e) : ℂ) =
          starRingEnd ℂ (x : ℂ)) :=
  ⟨galEquivAux q d e hqd, galEquivAux_sqrt_d q d e hqd, galEquivAux_sqrt_q q d e hqd,
    galEquivAux_zeta q d e hqd, galEquivAux_conj q d e hqd⟩

/-- JustRH §4, `prop:aux-field`. The clause on `ζ_M + ζ_M⁻¹` fixes the identification of the
`H` factor; the manuscript uses it in its proof and in the Frobenius computation after it. -/
theorem aux_field (q d e : ℕ) [Fact q.Prime] [Fact d.Prime] (hqd : AuxPrimes q d)
    (he : 1 ≤ e) :
    (IsCyclic (AuxH e) ∧ Nat.card (AuxH e) = 2 ^ e) ∧
    FiniteDimensional ℚ (auxField q d e) ∧
    NumberField.IsCMField (auxField q d e) ∧
    (∀ x : auxField q d e,
      x ∈ NumberField.maximalRealSubfield (auxField q d e) ↔
        (x : ℂ) ∈ auxRealField q d e) ∧
    IsGalois ℚ (auxField q d e) ∧
    ∃ σ : AuxGal e ≃* (auxField q d e ≃ₐ[ℚ] auxField q d e),
      (∀ (g : AuxGal e) (x : auxField q d e), (x : ℂ) = sqrtNeg d →
        ((σ g x : auxField q d e) : ℂ) = coordSign g.1 * sqrtNeg d) ∧
      (∀ (g : AuxGal e) (x : auxField q d e), (x : ℂ) = sqrtNeg q →
        ((σ g x : auxField q d e) : ℂ) = coordSign g.2.1 * sqrtNeg q) ∧
      (∀ (g : AuxGal e) (a : (ZMod (levelM e))ˣ), g.2.2 = QuotientGroup.mk a →
        ∀ x : auxField q d e, (x : ℂ) = zetaM e + (zetaM e)⁻¹ →
          ((σ g x : auxField q d e) : ℂ) =
            zetaM e ^ (a : ZMod (levelM e)).val + (zetaM e ^ (a : ZMod (levelM e)).val)⁻¹) ∧
      (∀ x : auxField q d e,
        ((σ (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, 1) x : auxField q d e) : ℂ) =
          starRingEnd ℂ (x : ℂ)) := by
  exact ⟨auxH_cyclic_card e he, auxField_finiteDimensional q d e hqd, auxField_isCM q d e,
    maxReal_iff q d e, auxField_isGalois q d e hqd, aux_field_galois q d e hqd⟩

/-! ## The characters `χ_ψ` -/

/-- The Dirichlet character modulo `Mqd` on which `ψ ∈ 𝒢^` is induced; `χ_ψ` of the manuscript
is its primitive character. -/
def chiPsi (q d e : ℕ) [Fact q.Prime] [Fact d.Prime] (ψ : AuxGal e →* ℂˣ) :
    DirichletCharacter ℂ (auxLevel q d e) :=
  MulChar.ofUnitHom (ψ.comp (coordHom q d e))

/-! ## The functions `G_η` -/

/-- `G_η(y) = ∑_{r ≤ y} Λ(r) η(r) (y/r - 1) + y L'(1,η)/L(1,η)`. -/
def Geta {N : ℕ} [NeZero N] (η : DirichletCharacter ℂ N) (y : ℝ) : ℂ :=
  (∑ r ∈ Finset.Icc 1 ⌊y⌋₊,
      (ArithmeticFunction.vonMangoldt r : ℂ) * η (r : ZMod N) * ((y / r - 1 : ℝ) : ℂ))
    + y * (deriv (DirichletCharacter.LFunction η) 1 / DirichletCharacter.LFunction η 1)

/-- `G_{χ}` for the primitive character `χ` attached to a Dirichlet character, with `G_1 = G`. -/
def Gprim {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (y : ℝ) : ℂ :=
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  if χ.conductor = 1 then (G y : ℂ) else Geta χ.primitiveCharacter y

/-- `2^e` is the least power of two that is at least `X`. -/
def IsLeastPowTwoExp (e : ℕ) (X : ℝ) : Prop :=
  X ≤ 2 ^ e ∧ ∀ e' < e, (2 : ℝ) ^ e' < X

/-! JustRH §4, `prop:field-window` (Paper 1, Proposition 4.2): the theorem `JustRH.field_window` is
stated and proved in `FieldWindow.lean`, with the statement that stood here. Its proof needs the
modules that import this file, so the declaration moved there when its `sorry` was replaced. -/


/-! ## `prop:field-window` from the cited inputs

The definitions below state, as hypotheses, the results of §5 of the 297-page manuscript
(commit `b50dae1`) that §4 invokes. `field_window_of_inputs` derives `prop:field-window` from
them; `FieldWindow.lean` proves the inputs in a scaled form and `field_window` itself. -/

section FieldWindowInputs
open Real Filter DirichletCharacter

/-- A Dirichlet character with real values. -/
def IsRealChar {N : ℕ} (χ : DirichletCharacter ℂ N) : Prop := ∀ a : ZMod N, (χ a).im = 0

/-- The right side of Proposition 5.3 of the 297-page manuscript (commit `b50dae1`, label
`thinprop`), at `y` with `t₀ = Real.log y`, for the constants `c₁, C₁` of its statement (C2). -/
def thinBound (c1 C1 lam cstar y : ℝ) : ℝ :=
  2 * Real.exp (-cstar * Real.log y) / cstar + C1 * lam ^ 4 *
    (2 * lam / c1 * Real.exp (-c1 * Real.log y / (2 * lam)) +
      8 / c1 ^ 2 * (1 + c1 * Real.sqrt (Real.log y) / 2) * Real.exp (-c1 * Real.sqrt (Real.log y) / 2))

/-- Proposition 5.3 (`thinprop`) of the manuscript at `b50dae1`, with its constants
`0 < c₁ ≤ 1/2` and `C₁ ≥ 1` from (C2). -/
def Prop53Input (c1 C1 : ℝ) : Prop :=
  0 < c1 ∧ c1 ≤ 1 / 2 ∧ 1 ≤ C1 ∧
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), 3 ≤ N → χ.IsPrimitive →
    ∀ lam cstar : ℝ, max 1 (Real.log N) ≤ lam → 0 < cstar → cstar ≤ 1 / 2 →
      (¬ IsRealChar χ ∨ ∀ β : ℝ, 1 - cstar < β → β < 1 →
        DirichletCharacter.LFunction χ β ≠ 0) →
      ∀ y : ℝ, 2 ≤ y → ‖Geta χ y‖ / y ≤ thinBound c1 C1 lam cstar y

/-- The paragraph after Proposition 5.3: the same decay for `G`, the trivial-character case,
from the second bound of (C2), with the constants of `Prop53Input`. -/
def TrivialDecayInput (c1 C1 : ℝ) : Prop :=
  ∀ y : ℝ, 2 ≤ y → |G y| / y ≤
    C1 * (8 / c1 ^ 2 * (1 + c1 * Real.sqrt (Real.log y) / 2) * Real.exp (-c1 * Real.sqrt (Real.log y) / 2))

/-- No zero in `(1 - 1/400, 1)` for the real primitive characters whose conductor `N` divides
`2^j·m` and is divisible by `ℓ`. -/
def RealZeroFree (m ℓ : ℕ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → IsRealChar χ →
    (∃ j : ℕ, N ∣ 2 ^ j * m) → ℓ ∣ N →
      ∀ β : ℝ, 1 - 1 / 400 < β → β < 1 → DirichletCharacter.LFunction χ β ≠ 0

/-- Theorem 5.10 (`stage1`) at `b50dae1` with `N₀ = 8`, `K = J`, `τ = ε`, for a prime `q` outside
the exceptional set: (iii) at the trivial `ξ`, and (i) for the real twists, in the form that
Corollary 5.13 (`realbox`, case `q ∣ N`, `d ∤ N`) gives. -/
def Stage1Input (ε J : ℝ) : Prop :=
  ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, ∃ q : ℕ, ∃ _ : Fact q.Prime, q % 8 = 3 ∧
    Y ^ (ε / 5) / 2 < Real.log q ∧ Real.log q ≤ Y ^ (ε / 5) ∧
    (∀ y ∈ Set.Icc Y (Y ^ J), ‖Geta (chiNeg q) y‖ ≤ y ^ (1 / 2 + ε)) ∧
    RealZeroFree q q

/-- Theorem 5.12 (`stage2`) at `b50dae1` with `N₀ = 8`, `K = J`, `τ = ε`, `z' = z log² Y`, for a
prime `d` outside the exceptional set: (iii) for `ξ` trivial and `a ∈ {0,1}`, and (i) for the real
twists, in the form that Corollary 5.13 (`realbox`, case `d ∣ N`) gives. -/
def Stage2Input (ε J : ℝ) : Prop :=
  ∃ Y₀ : ℝ, ∀ Y ≥ Y₀, ∀ q : ℕ, ∀ _ : Fact q.Prime, q % 8 = 3 →
    Y ^ (ε / 5) / 2 < Real.log q → Real.log q ≤ Y ^ (ε / 5) →
    ∃ d : ℕ, ∃ _ : Fact d.Prime, d % 16 = 7 ∧ q ∣ d + 1 ∧
      Y ^ (ε / 5) * Real.log Y ^ 2 / 2 < Real.log d ∧ Real.log d ≤ Y ^ (ε / 5) * Real.log Y ^ 2 ∧
      (∀ y ∈ Set.Icc Y (Y ^ J),
        ‖Geta (chiNeg d) y‖ ≤ y ^ (1 / 2 + ε) ∧ ‖Geta (chiNegProd q d) y‖ ≤ y ^ (1 / 2 + ε)) ∧
      RealZeroFree (q * d) d


/-! ## Asymptotics -/

lemma eventually_powers {A a b1 b2 : ℝ} (K B1 B2 : ℝ) (hA : 0 < A) (ha : 0 < a) (h1 : b1 < a)
    (h2 : b2 < a) : ∀ᶠ x : ℝ in atTop, K + B1 * x ^ b1 + B2 * x ^ b2 ≤ A * x ^ a := by
  have t0 : Tendsto (fun x : ℝ => x ^ (-a)) atTop (nhds 0) := tendsto_rpow_neg_atTop ha
  have t1 : Tendsto (fun x : ℝ => x ^ (-(a - b1))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have t2 : Tendsto (fun x : ℝ => x ^ (-(a - b2))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hT : Tendsto (fun x : ℝ => K * x ^ (-a) + B1 * x ^ (-(a - b1)) + B2 * x ^ (-(a - b2)))
      atTop (nhds 0) := by
    simpa using ((t0.const_mul K).add (t1.const_mul B1)).add (t2.const_mul B2)
  filter_upwards [hT.eventually (gt_mem_nhds hA), eventually_gt_atTop 0] with x hx hx0
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
  have e0 : x ^ (-a) * x ^ a = 1 := by rw [← Real.rpow_add hx0]; simp
  have e1 : x ^ (-(a - b1)) * x ^ a = x ^ b1 := by rw [← Real.rpow_add hx0]; congr 1; ring
  have e2 : x ^ (-(a - b2)) * x ^ a = x ^ b2 := by rw [← Real.rpow_add hx0]; congr 1; ring
  have key := mul_lt_mul_of_pos_right hx hxa
  have expand : (K * x ^ (-a) + B1 * x ^ (-(a - b1)) + B2 * x ^ (-(a - b2))) * x ^ a =
      K + B1 * x ^ b1 + B2 * x ^ b2 := by
    rw [add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, e0, e1, e2, mul_one]
  linarith

lemma mul_exp_le_third {P Q R : ℝ} (hP : 0 < P) (h : Real.log P + Real.log 3 + R ≤ Q) :
    P * Real.exp (-Q) ≤ Real.exp (-R) / 3 := by
  rw [show P = Real.exp (Real.log P) from (Real.exp_log hP).symm, ← Real.exp_add,
    show Real.exp (-R) / 3 = Real.exp (-R - Real.log 3) by rw [Real.exp_sub, Real.exp_log (by norm_num)]]
  exact Real.exp_le_exp.mpr (by linarith)

lemma one_add_mul_exp_le (u : ℝ) (hu : 0 ≤ u) : (1 + u) * Real.exp (-u) ≤ 2 * Real.exp (-(u / 2)) := by
  have h1 : 1 + u ≤ 2 * Real.exp (u / 2) := by
    have := Real.add_one_le_exp (u / 2); nlinarith [Real.exp_pos (u / 2)]
  calc (1 + u) * Real.exp (-u) ≤ 2 * Real.exp (u / 2) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2 * Real.exp (-(u / 2)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma lam_bound_pow {ε x : ℝ} (hε : 0 < ε) (hx : 1 ≤ x) :
    6 * x ^ (ε / 5) * Real.log x ^ 2 ≤ 6 / (ε / 480) ^ 2 * x ^ (ε / 5 + 2 * (ε / 480)) := by
  have hδ : 0 < ε / 480 := by positivity
  have hlog : Real.log x ≤ x ^ (ε / 480) / (ε / 480) := Real.log_le_rpow_div (by linarith) hδ
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hx0 : 0 < x := by linarith
  have hsq : Real.log x ^ 2 ≤ (x ^ (ε / 480) / (ε / 480)) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
  calc 6 * x ^ (ε / 5) * Real.log x ^ 2 ≤ 6 * x ^ (ε / 5) * (x ^ (ε / 480) / (ε / 480)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 6 / (ε / 480) ^ 2 * x ^ (ε / 5 + 2 * (ε / 480)) := by
        rw [Real.rpow_add hx0, div_pow, ← Real.rpow_natCast (x ^ (ε / 480)), ← Real.rpow_mul hx0.le]
        push_cast
        field_simp


lemma log_ge_of_ge_exp_div {a y : ℝ} (hy : Real.exp a / 3 ≤ y) : a - Real.log 3 ≤ Real.log y := by
  have h3 : 0 < Real.exp a / 3 := by positivity
  have := Real.log_le_log h3 hy
  rwa [Real.log_div (Real.exp_pos a).ne' (by norm_num), Real.log_exp] at this

lemma sqrt_rpow_third {x ε : ℝ} (hx : 0 ≤ x) : Real.sqrt (x ^ (ε / 3)) = x ^ (ε / 6) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; congr 1; ring

lemma term1 {cstar t T R : ℝ} (hcs : 0 < cstar) (ht : T / 2 ≤ t)
    (h : Real.log (2 / cstar) + Real.log 3 + R ≤ cstar / 2 * T) :
    2 * Real.exp (-cstar * t) / cstar ≤ Real.exp (-R) / 3 := by
  have e : 2 * Real.exp (-cstar * t) / cstar = (2 / cstar) * Real.exp (-(cstar * t)) := by ring_nf
  rw [e]
  refine le_trans ?_ (mul_exp_le_third (P := 2 / cstar) (Q := cstar / 2 * T) (by positivity) h)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

lemma term2 {c1 C1 lam t T L R : ℝ} (hc1 : 0 < c1) (hC1 : 0 < C1) (hlam : 0 < lam)
    (hL : lam ≤ L) (hT : 0 ≤ T) (ht : T / 2 ≤ t)
    (h : Real.log (2 * C1 / c1 * L ^ 5) + Real.log 3 + R ≤ c1 * T / (4 * L)) :
    C1 * lam ^ 4 * (2 * lam / c1 * Real.exp (-c1 * t / (2 * lam))) ≤ Real.exp (-R) / 3 := by
  have hL0 : 0 < L := hlam.trans_le hL
  have hexp : Real.exp (-c1 * t / (2 * lam)) ≤ Real.exp (-(c1 * T / (4 * L))) := by
    apply Real.exp_le_exp.mpr
    have h1 : c1 * T / (4 * L) ≤ c1 * t / (2 * L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (show T ≤ 2 * t by linarith) (by positivity : (0:ℝ) ≤ c1 * (2 * L))]
    have h2 : c1 * t / (2 * L) ≤ c1 * t / (2 * lam) :=
      div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by linarith)
    have : -c1 * t / (2 * lam) = -(c1 * t / (2 * lam)) := by ring
    linarith
  have hpow : lam ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ hlam.le hL 5
  calc C1 * lam ^ 4 * (2 * lam / c1 * Real.exp (-c1 * t / (2 * lam)))
        = 2 * C1 / c1 * lam ^ 5 * Real.exp (-c1 * t / (2 * lam)) := by ring
    _ ≤ 2 * C1 / c1 * L ^ 5 * Real.exp (-(c1 * T / (4 * L))) := by
        apply mul_le_mul _ hexp (Real.exp_pos _).le (by positivity)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ Real.exp (-R) / 3 := mul_exp_le_third (by positivity) h

lemma term3 {c1 C1 lam t S L R : ℝ} (hc1 : 0 < c1) (hC1 : 0 < C1) (hlam : 0 < lam)
    (hL : lam ≤ L) (hS : 0 ≤ S) (ht : S ^ 2 / 4 ≤ t)
    (h : Real.log (16 * C1 / c1 ^ 2 * L ^ 4) + Real.log 3 + R ≤ c1 / 8 * S) :
    C1 * lam ^ 4 * (8 / c1 ^ 2 * (1 + c1 * Real.sqrt t / 2) * Real.exp (-c1 * Real.sqrt t / 2)) ≤
      Real.exp (-R) / 3 := by
  have hL0 : 0 < L := hlam.trans_le hL
  have hsq : S / 2 ≤ Real.sqrt t := by
    rw [show S / 2 = Real.sqrt ((S / 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  set u := c1 * Real.sqrt t / 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have h1 := one_add_mul_exp_le u hu0
  have hexp : Real.exp (-(u / 2)) ≤ Real.exp (-(c1 / 8 * S)) := Real.exp_le_exp.mpr (by rw [hu]; nlinarith)
  have hpow : lam ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hlam.le hL 4
  have e : -c1 * Real.sqrt t / 2 = -u := by rw [hu]; ring
  rw [e]
  calc C1 * lam ^ 4 * (8 / c1 ^ 2 * (1 + u) * Real.exp (-u))
        = 8 * C1 / c1 ^ 2 * lam ^ 4 * ((1 + u) * Real.exp (-u)) := by ring
    _ ≤ 8 * C1 / c1 ^ 2 * L ^ 4 * (2 * Real.exp (-(c1 / 8 * S))) := by
        apply mul_le_mul _ (h1.trans (by linarith)) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 16 * C1 / c1 ^ 2 * L ^ 4 * Real.exp (-(c1 / 8 * S)) := by ring
    _ ≤ Real.exp (-R) / 3 := mul_exp_le_third (by positivity) h


lemma log_KL {K x p : ℝ} (n : ℕ) (C : ℝ) (hC : 0 < C) (hK : 0 < K) (hx : 0 < x) :
    Real.log (C * (K * x ^ p) ^ n) = Real.log C + n * (Real.log K + p * Real.log x) := by
  rw [Real.log_mul hC.ne' (by positivity), Real.log_pow, Real.log_mul hK.ne' (by positivity),
    Real.log_rpow hx]

/-- The asymptotic step of Proposition 4.2: once `x` is large, Proposition 5.3's bound and
the trivial-character bound both fall below `Real.exp (-x^(ε/8))` for `y ≥ Real.exp (x^(ε/3)) / 3`. -/
lemma thin_eventually (ε c1 C1 cstar : ℝ) (hε : 0 < ε) (hc1 : 0 < c1) (hC1 : 0 < C1)
    (hcs : 0 < cstar) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, Real.exp (x ^ (ε / 3)) / 3 ≤ y →
      2 ≤ y ∧
      C1 * (8 / c1 ^ 2 * (1 + c1 * Real.sqrt (Real.log y) / 2) * Real.exp (-c1 * Real.sqrt (Real.log y) / 2)) ≤
        Real.exp (-(x ^ (ε / 8))) ∧
      ∀ lam : ℝ, 1 ≤ lam → lam ≤ 6 * x ^ (ε / 5) * Real.log x ^ 2 →
        thinBound c1 C1 lam cstar y ≤ Real.exp (-(x ^ (ε / 8))) := by
  set δ := ε / 480 with hδ
  set p := ε / 5 + 2 * δ with hp
  set K1 := 6 / δ ^ 2 with hK1
  have hδ0 : 0 < δ := by positivity
  have hK10 : 0 < K1 := by positivity
  have hp0 : 0 < p := by positivity
  have hE1 : ∀ᶠ x : ℝ in atTop, 4 * Real.log 3 ≤ x ^ (ε / 3) :=
    (tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _
  have hF1 := eventually_powers (A := cstar / 2) (a := ε / 3) (b1 := ε / 8) (b2 := 0)
    (Real.log (2 / cstar) + Real.log 3) 1 0 (by positivity) (by positivity) (by linarith) (by positivity)
  have hF2 := eventually_powers (A := c1 / (4 * K1)) (a := ε / 3 - p) (b1 := δ) (b2 := ε / 8)
    (Real.log (2 * C1 / c1) + 5 * Real.log K1 + Real.log 3) (5 * p / δ) 1 (by positivity)
    (by rw [hp, hδ]; linarith) (by rw [hp, hδ]; linarith) (by rw [hp, hδ]; linarith)
  have hF3 := eventually_powers (A := c1 / 8) (a := ε / 6) (b1 := δ) (b2 := ε / 8)
    (Real.log (16 * C1 / c1 ^ 2) + 4 * Real.log K1 + Real.log 3) (4 * p / δ) 1 (by positivity)
    (by positivity) (by rw [hδ]; linarith) (by linarith)
  have hF4 := eventually_powers (A := c1 / 8) (a := ε / 6) (b1 := ε / 8) (b2 := 0)
    (Real.log (16 * C1 / c1 ^ 2) + Real.log 3) 1 0 (by positivity) (by positivity) (by linarith)
    (by positivity)
  filter_upwards [eventually_ge_atTop 1, hE1, hF1, hF2, hF3, hF4] with x hx1 hE hf1 hf2 hf3 hf4
  intro y hy
  have hx0 : 0 < x := by linarith
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hT0 : 0 ≤ x ^ (ε / 3) := (Real.rpow_pos_of_pos hx0 _).le
  have hS0 : 0 ≤ x ^ (ε / 6) := (Real.rpow_pos_of_pos hx0 _).le
  have hST : (x ^ (ε / 6)) ^ 2 = x ^ (ε / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  have ht : x ^ (ε / 3) / 2 ≤ Real.log y := by
    have := log_ge_of_ge_exp_div hy; linarith
  have ht' : (x ^ (ε / 6)) ^ 2 / 4 ≤ Real.log y := by rw [hST]; linarith
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
  have hlogx : p * Real.log x ≤ p / δ * x ^ δ := by
    have := Real.log_le_rpow_div hx0.le hδ0
    calc p * Real.log x ≤ p * (x ^ δ / δ) := mul_le_mul_of_nonneg_left this hp0.le
      _ = p / δ * x ^ δ := by ring
  refine ⟨?_, ?_, ?_⟩
  · have h81 : Real.exp (4 * Real.log 3) = 81 := by
      rw [show 4 * Real.log 3 = Real.log (3 ^ 4) by rw [Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
      norm_num
    have := Real.exp_le_exp.mpr hE
    rw [h81] at this
    linarith
  · have := term3 (lam := 1) (L := 1) (R := x ^ (ε / 8)) hc1 hC1 one_pos le_rfl hS0 ht'
      (by simp only [one_pow, mul_one]; simpa using hf4)
    simp only [one_pow, mul_one] at this
    linarith [Real.exp_pos (-(x ^ (ε / 8)))]
  intro lam hlam1 hlamx
  have hlamK : lam ≤ K1 * x ^ p := hlamx.trans (lam_bound_pow hε hx1)
  have hlam0 : 0 < lam := by linarith
  have T1 := term1 (t := Real.log y) (R := x ^ (ε / 8)) hcs ht (by simpa using hf1)
  have T2 := term2 (C1 := C1) (lam := lam) (R := x ^ (ε / 8)) hc1 hC1 hlam0 hlamK hT0 ht (by
    rw [log_KL 5 _ (by positivity) hK10 hx0]
    have e : c1 * x ^ (ε / 3) / (4 * (K1 * x ^ p)) = c1 / (4 * K1) * x ^ (ε / 3 - p) := by
      rw [Real.rpow_sub hx0]; field_simp
    rw [e]; push_cast
    have a : 5 * (Real.log K1 + p * Real.log x) ≤ 5 * Real.log K1 + 5 * p / δ * x ^ δ := by
      rw [show 5 * p / δ * x ^ δ = 5 * (p / δ * x ^ δ) by ring]; linarith
    linarith)
  have T3 := term3 (lam := lam) (R := x ^ (ε / 8)) hc1 hC1 hlam0 hlamK hS0 ht' (by
    rw [log_KL 4 _ (by positivity) hK10 hx0]; push_cast
    have a : 4 * (Real.log K1 + p * Real.log x) ≤ 4 * Real.log K1 + 4 * p / δ * x ^ δ := by
      rw [show 4 * p / δ * x ^ δ = 4 * (p / δ * x ^ δ) by ring]; linarith
    linarith)
  unfold thinBound
  have e : 2 * Real.exp (-cstar * Real.log y) / cstar + C1 * lam ^ 4 *
      (2 * lam / c1 * Real.exp (-c1 * Real.log y / (2 * lam)) +
        8 / c1 ^ 2 * (1 + c1 * Real.sqrt (Real.log y) / 2) * Real.exp (-c1 * Real.sqrt (Real.log y) / 2)) =
      2 * Real.exp (-cstar * Real.log y) / cstar +
      C1 * lam ^ 4 * (2 * lam / c1 * Real.exp (-c1 * Real.log y / (2 * lam))) +
      C1 * lam ^ 4 * (8 / c1 ^ 2 * (1 + c1 * Real.sqrt (Real.log y) / 2) * Real.exp (-c1 * Real.sqrt (Real.log y) / 2)) := by
    ring
  rw [e]; linarith


/-! ## Characters -/

lemma real_unit_sq {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ : IsRealChar χ) (w : (ZMod N)ˣ) :
    (MulChar.toUnitHom χ w) ^ 2 = 1 := by
  ext
  have hn := χ.unit_norm_eq_one w
  have him := hχ (w : ZMod N)
  simp only [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, Units.val_one]
  set z := χ (w : ZMod N)
  have h2 : z.re ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hn, Complex.normSq_apply, him] at this; nlinarith
  apply Complex.ext <;> simp [sq, him]
  nlinarith

lemma unitsMap_neg_one {m n : ℕ} (h : m ∣ n) : ZMod.unitsMap h (-1) = -1 := by
  ext; simp [ZMod.unitsMap_def]
lemma ker_eight_sq {m : ℕ} (hm : 3 ≤ m) (u : (ZMod (2 ^ m))ˣ)
    (hu : ZMod.unitsMap (pow_dvd_pow 2 hm) u = 1) : ∃ w, u = w ^ 2 := by
  have hu' : u ∈ Subgroup.zpowers ZMod.unitFive ⊔ Subgroup.zpowers (-1) := by
    rw [(ZMod.isComplement'_zpowers_unitFive_neg_one m).sup_eq_top]; exact Subgroup.mem_top u
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup.1 hu'
  obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  rw [map_mul, map_zpow, map_zpow, ZMod.unitsMap_unitFive, unitsMap_neg_one] at hu
  have h5 : (ZMod.unitFive : (ZMod (2 ^ 3))ˣ) ^ (2 : ℤ) = 1 := by decide
  have h1 : ((-1) : (ZMod (2 ^ 3))ˣ) ^ (2 : ℤ) = 1 := by decide
  rw [zpow_eq_zpow_emod a h5, zpow_eq_zpow_emod b h1] at hu
  have key : a % 2 = 0 ∧ b % 2 = 0 := by
    rcases Int.emod_two_eq a with ha | ha <;> rcases Int.emod_two_eq b with hb | hb <;>
      rw [ha, hb] at hu
    · exact ⟨ha, hb⟩
    all_goals exact absurd hu (by decide)
  refine ⟨ZMod.unitFive ^ (a / 2) * (-1) ^ (b / 2), ?_⟩
  rw [mul_pow, ← zpow_natCast, ← zpow_natCast ((-1 : (ZMod (2 ^ m))ˣ) ^ (b / 2)), ← zpow_mul,
    ← zpow_mul]
  congr 2 <;> push_cast <;> omega

/-- A real primitive character whose conductor is a power of two has conductor at most `8`. -/
lemma real_prim_two_pow_le_eight {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hp : χ.IsPrimitive) (hr : IsRealChar χ) (k : ℕ) (hN : N ∣ 2 ^ k) : N ≤ 8 := by
  obtain ⟨m, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hN
  by_contra hlt
  push_neg at hlt
  have hm : 3 ≤ m := by
    by_contra h
    have : 2 ^ m ≤ 2 ^ 2 := Nat.pow_le_pow_right two_pos (by omega)
    omega
  have hft : χ.FactorsThrough (2 ^ 3) := by
    rw [factorsThrough_iff_ker_unitsMap (pow_dvd_pow 2 hm)]
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    obtain ⟨w, rfl⟩ := ker_eight_sq hm u hu
    rw [map_pow, real_unit_sq hr]
  have hc : χ.conductor ≤ 2 ^ 3 := Nat.sInf_le ((mem_conductorSet_iff χ).2 hft)
  unfold DirichletCharacter.IsPrimitive at hp
  omega

lemma eventually_L_ne_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∀ᶠ β : ℝ in nhds 1, LFunction χ β ≠ 0 := by
  have hc : ContinuousAt (fun β : ℝ => LFunction χ β) 1 :=
    (differentiable_LFunction hχ).continuous.continuousAt.comp Complex.continuous_ofReal.continuousAt
  exact hc.eventually_ne (by simpa using LFunction_apply_one_ne_zero hχ)

/-- A uniform zero-free interval left of `1` for the nontrivial characters of level at most `8`. -/
lemma exists_c8 : ∃ c > 0, ∀ (N : ℕ) [NeZero N], N ≤ 8 → ∀ χ : DirichletCharacter ℂ N, χ ≠ 1 →
    ∀ β : ℝ, 1 - c < β → β < 1 → LFunction χ β ≠ 0 := by
  have hev : ∀ᶠ β : ℝ in nhds 1, ∀ i : Fin 8, ∀ χ : DirichletCharacter ℂ (i + 1), χ ≠ 1 →
      LFunction χ β ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro χ
    by_cases hχ : χ = 1
    · exact Filter.Eventually.of_forall fun _ h => absurd hχ h
    · exact (eventually_L_ne_zero χ hχ).mono fun _ h _ => h
  obtain ⟨c, hc, h⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨c, hc, fun N _ hN χ hχ β hβ1 hβ2 => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := NeZero.ne N; omega⟩
  have := h (y := β) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) ⟨n, by omega⟩ χ hχ
  exact this

/-- A primitive character of level at least `3` is nontrivial. -/
lemma prim_ne_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hp : χ.IsPrimitive)
    (hN : 3 ≤ N) : χ ≠ 1 := by
  rintro rfl
  have := (eq_one_iff_conductor_eq_one (χ := (1 : DirichletCharacter ℂ N))).1 rfl
  unfold DirichletCharacter.IsPrimitive at hp
  omega

/-- No primitive character has level `2`. -/
lemma prim_level_ne_two {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (hp : ψ.IsPrimitive) :
    N ≠ 2 := by
  rintro rfl
  have hu : ∀ a : (ZMod 2)ˣ, a = 1 := by decide
  have h1 : ψ = 1 := MulChar.ext fun a => by rw [hu a]; simp
  have := (eq_one_iff_conductor_eq_one (χ := ψ)).1 h1
  unfold DirichletCharacter.IsPrimitive at hp
  omega


/-- The size of `λ = Real.log (Mqd)` for `x` in the window. -/
lemma log_auxLevel_le {q d e : ℕ} {U x ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 52) (hU : 1 ≤ U)
    (hUx : U ≤ x) (hq0 : 0 < q) (hd0 : 0 < d) (hq : Real.log q ≤ U ^ (ε / 5))
    (hd : Real.log d ≤ U ^ (ε / 5) * Real.log U ^ 2) (he : IsLeastPowTwoExp e (x ^ (2 + 8 * ε)))
    (h8 : 8 ≤ x) (h3 : 3 ≤ Real.log x) :
    Real.log (auxLevel q d e) ≤ 6 * x ^ (ε / 5) * Real.log x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hX1 : 1 ≤ x ^ (2 + 8 * ε) := Real.one_le_rpow (by linarith) (by linarith)
  have h2e : (2 : ℝ) ^ e ≤ 2 * x ^ (2 + 8 * ε) := by
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · simp; linarith
    · have := he.2 (e - 1) (by omega)
      calc (2 : ℝ) ^ e = 2 * 2 ^ (e - 1) := by
            rw [← pow_succ']; congr 1; omega
        _ ≤ 2 * x ^ (2 + 8 * ε) := by linarith
  have hlog2e : Real.log ((2 : ℝ) ^ e) ≤ Real.log 2 + (2 + 8 * ε) * Real.log x := by
    have := Real.log_le_log (by positivity) h2e
    rwa [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0] at this
  have hcast : ((auxLevel q d e : ℕ) : ℝ) = 4 * 2 ^ e * q * d := by
    simp [auxLevel, levelM]
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  rw [hcast, Real.log_mul (by positivity) hd'.ne', Real.log_mul (by positivity) hq'.ne',
    Real.log_mul (by norm_num) (by positivity)]
  have h48 : Real.log 4 + Real.log 2 = Real.log 8 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hP : U ^ (ε / 5) ≤ x ^ (ε / 5) := Real.rpow_le_rpow (by linarith) hUx (by positivity)
  have hP1 : 1 ≤ x ^ (ε / 5) := Real.one_le_rpow (by linarith) (by positivity)
  have hLU0 : 0 ≤ Real.log U := Real.log_nonneg hU
  have hLU : Real.log U ≤ Real.log x := Real.log_le_log (by linarith) hUx
  have hL2 : Real.log U ^ 2 ≤ Real.log x ^ 2 := pow_le_pow_left₀ hLU0 hLU 2
  have hl8 : Real.log 8 ≤ Real.log x := Real.log_le_log (by norm_num) h8
  have hdx : Real.log d ≤ x ^ (ε / 5) * Real.log x ^ 2 :=
    hd.trans (mul_le_mul hP hL2 (by positivity) (by positivity))
  have h3L : (2 + 8 * ε) * Real.log x ≤ 3 * Real.log x := by nlinarith
  set P := x ^ (ε / 5)
  set L := Real.log x
  have hA : L ≤ L ^ 2 := by nlinarith
  have hB : L ^ 2 ≤ P * L ^ 2 := by nlinarith [sq_nonneg L]
  have hC : P ≤ P * L ^ 2 := by nlinarith
  linarith

/-- `prop:field-window`, conditional on the cited inputs. -/
theorem field_window_of_inputs (ε J : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 52) (_hJ : 1 < J)
    (c1 C1 : ℝ) (h53 : Prop53Input c1 C1) (htriv : TrivialDecayInput c1 C1)
    (hS1 : Stage1Input ε J) (hS2 : Stage2Input ε J) :
    ∃ U₀ : ℝ, ∀ U ≥ U₀, ∃ q d : ℕ, ∃ (_ : Fact q.Prime) (_ : Fact d.Prime),
      AuxPrimes q d ∧
      (∀ y ∈ Set.Icc U (U ^ J),
        ‖Geta (chiNeg q) y‖ ≤ y ^ (1 / 2 + ε) ∧
        ‖Geta (chiNeg d) y‖ ≤ y ^ (1 / 2 + ε) ∧
        ‖Geta (chiNegProd q d) y‖ ≤ y ^ (1 / 2 + ε)) ∧
      ∀ x ∈ Set.Icc U (U ^ J), ∀ e : ℕ, IsLeastPowTwoExp e (x ^ (2 + 8 * ε)) →
        ∀ ψ : AuxGal e →* ℂˣ, ∀ y : ℝ, Real.exp (x ^ (ε / 3)) / 3 ≤ y →
          ‖Gprim (chiPsi q d e ψ) y‖ / y ≤ Real.exp (-(x ^ (ε / 8))) := by
  obtain ⟨hc1, hc1', hC1, h53⟩ := h53
  obtain ⟨Y1, hS1⟩ := hS1
  obtain ⟨Y2, hS2⟩ := hS2
  obtain ⟨c8, hc8, hc8'⟩ := exists_c8
  set cstar := min (1 / 400 : ℝ) c8 with hcstar
  have hcs0 : 0 < cstar := lt_min (by norm_num) hc8
  have hcs1 : cstar ≤ 1 / 400 := min_le_left _ _
  have hcs2 : cstar ≤ c8 := min_le_right _ _
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.1
    (thin_eventually ε c1 C1 cstar hε hc1 (by linarith) hcs0)
  refine ⟨max (max Y1 Y2) (max X0 (max 8 (Real.exp 3))), fun U hU => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hU
  obtain ⟨⟨hUY1, hUY2⟩, hUX0, hU8, hUe3⟩ := hU
  have hU1 : 1 ≤ U := by linarith
  have hU0 : 0 < U := by linarith
  have hlogU : 3 ≤ Real.log U := by
    have := Real.log_le_log (Real.exp_pos 3) hUe3; rwa [Real.log_exp] at this
  obtain ⟨q, hq, hq8, hqlo, hqhi, hqwin, hRZ1⟩ := hS1 U hUY1
  obtain ⟨d, hd, hd16, hqd, hdlo, hdhi, hdwin, hRZ2⟩ := hS2 U hUY2 q hq hq8 hqlo hqhi
  have hPU : 0 < U ^ (ε / 5) := Real.rpow_pos_of_pos hU0 _
  have hne : q ≠ d := by
    rintro rfl
    have : U ^ (ε / 5) * 9 ≤ U ^ (ε / 5) * Real.log U ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hPU.le
    linarith
  refine ⟨q, d, hq, hd, ⟨hne, hq8, hd16, hqd⟩, fun y hy => ?_, ?_⟩
  · exact ⟨hqwin y hy, (hdwin y hy).1, (hdwin y hy).2⟩
  intro x hx e he ψ y hy
  have hxU : U ≤ x := hx.1
  have hx8 : 8 ≤ x := by linarith
  have hlogx : 3 ≤ Real.log x := hlogU.trans (Real.log_le_log hU0 hxU)
  obtain ⟨hy2, htrivb, hthin⟩ := hX0 x (by linarith) y hy
  have hy0 : 0 < y := by linarith
  have hlam := log_auxLevel_le (q := q) (d := d) (e := e) hε hε' hU1 hxU hq.out.pos hd.out.pos
    hqhi hdhi he hx8 hlogx
  set χ := chiPsi q d e ψ
  unfold Gprim
  split_ifs with hcond
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact (htriv y hy2).trans htrivb
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  set N := χ.conductor with hN
  set χ₀ := χ.primitiveCharacter
  have hp : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hN0 : N ≠ 0 := NeZero.ne N
  have hN2 : N ≠ 2 := prim_level_ne_two χ₀ hp
  have hN3 : 3 ≤ N := by omega
  have hdvd : N ∣ auxLevel q d e := χ.conductor_dvd_level
  have hlevel : auxLevel q d e = 2 ^ (e + 2) * (q * d) := by
    simp only [auxLevel, levelM]; ring
  have hlogN : Real.log N ≤ Real.log (auxLevel q d e) := by
    apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hN0)
    exact_mod_cast Nat.le_of_dvd (by simp [auxLevel, levelM, hq.out.pos, hd.out.pos]) hdvd
  have hP1 : 1 ≤ 6 * x ^ (ε / 5) * Real.log x ^ 2 := by
    have : 1 ≤ x ^ (ε / 5) := Real.one_le_rpow (by linarith) (by positivity)
    nlinarith
  have hzero : ¬ IsRealChar χ₀ ∨ ∀ β : ℝ, 1 - cstar < β → β < 1 →
      DirichletCharacter.LFunction χ₀ β ≠ 0 := by
    by_cases hreal : IsRealChar χ₀
    · right
      intro β hβ1 hβ2
      have hβ' : 1 - 1 / 400 < β := by linarith
      by_cases hdN : d ∣ N
      · exact hRZ2 N χ₀ hp hreal ⟨e + 2, hlevel ▸ hdvd⟩ hdN β hβ' hβ2
      have hcopd : Nat.Coprime d N := (Nat.Prime.coprime_iff_not_dvd hd.out).2 hdN
      have hN1 : N ∣ 2 ^ (e + 2) * q := by
        rw [hlevel, ← mul_assoc] at hdvd
        exact hcopd.symm.dvd_of_dvd_mul_right hdvd
      by_cases hqN : q ∣ N
      · exact hRZ1 N χ₀ hp hreal ⟨e + 2, hN1⟩ hqN β hβ' hβ2
      have hcopq : Nat.Coprime q N := (Nat.Prime.coprime_iff_not_dvd hq.out).2 hqN
      have hN2' : N ∣ 2 ^ (e + 2) := hcopq.symm.dvd_of_dvd_mul_right hN1
      have h8 : N ≤ 8 := real_prim_two_pow_le_eight χ₀ hp hreal (e + 2) hN2'
      exact hc8' N h8 χ₀ (prim_ne_one χ₀ hp hN3) β (by linarith) hβ2
    · left; exact hreal
  have hb := h53 N χ₀ hN3 hp (max 1 (Real.log N)) cstar le_rfl hcs0 (by linarith) hzero y hy2
  exact hb.trans (hthin _ (le_max_left _ _) (max_le hP1 (hlogN.trans hlam)))

end FieldWindowInputs

end JustRH
