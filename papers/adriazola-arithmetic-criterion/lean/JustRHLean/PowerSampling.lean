import JustRHLean.Criterion

/-!
# JustRH, Section 2: samples at perfect powers (`cor:power-sampling`)

The bound `G(n^k) ≤ C (n^k)^θ` at the perfect `k`th powers of arbitrarily large windows excludes
zeros with real part greater than `θ`. The proof reduces to `sparse_sampling`. Choose `r` with
`1 + 1/r < λ` and `a = ⌈Y^{1/(rk)}⌉`. The `k`th powers `(a^r + i)^k`, `0 ≤ i ≤ a^{r+1} - a^r`,
form a mesh from `W = a^{rk}` to `W^{1 + 1/r} = a^{(r+1)k}` inside `[Y, Y^λ]`, with gaps at most
`k 2^{k-1} u^{1 - 1/k}`.
-/

noncomputable section

namespace JustRH

open Set Filter Topology

/-- The gap between consecutive `k`th powers. -/
lemma pow_succ_sub_pow_le {k : ℕ} (hk : 1 ≤ k) {n : ℝ} (hn : 1 ≤ n) :
    (n + 1) ^ k - n ^ k ≤ (k * 2 ^ (k - 1) : ℝ) * (n ^ k) ^ (1 - 1 / (k : ℝ)) := by
  have hn0 : 0 < n := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  -- Bernoulli: `n^k ≥ (n+1)^k (1 - k/(n+1))`
  have hB := one_add_mul_le_pow (a := -(1 / (n + 1))) (by
    have : 1 / (n + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith) k
  have hratio : 1 + -(1 / (n + 1)) = n / (n + 1) := by field_simp; ring
  rw [hratio, div_pow] at hB
  have hpos : 0 < (n + 1) ^ k := by positivity
  have h1 : (n + 1) ^ k - n ^ k ≤ k * (n + 1) ^ (k - 1) := by
    have h2 : (1 + (k : ℝ) * -(1 / (n + 1))) * (n + 1) ^ k ≤ n ^ k := by
      rw [le_div_iff₀ hpos] at hB; exact hB
    have h3 : (n + 1) ^ k = (n + 1) ^ (k - 1) * (n + 1) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have h4 : (1 + (k : ℝ) * -(1 / (n + 1))) * (n + 1) ^ k =
        (n + 1) ^ k - k * (n + 1) ^ (k - 1) := by
      rw [h3]; field_simp; ring
    linarith
  have h5 : (n + 1) ^ (k - 1) ≤ 2 ^ (k - 1) * n ^ (k - 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have h6 : (n ^ k) ^ (1 - 1 / (k : ℝ)) = n ^ (k - 1) := by
    rw [← Real.rpow_natCast n k, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast n (k - 1)]
    congr 1
    rw [Nat.cast_sub hk, Nat.cast_one, mul_sub, mul_one, mul_one_div, div_self hk0.ne']
  rw [h6]
  calc (n + 1) ^ k - n ^ k ≤ k * (n + 1) ^ (k - 1) := h1
    _ ≤ k * (2 ^ (k - 1) * n ^ (k - 1)) := mul_le_mul_of_nonneg_left h5 hk0.le
    _ = k * 2 ^ (k - 1) * n ^ (k - 1) := by ring

/-- JustRH Section 2, `cor:power-sampling`. -/
theorem power_sampling (k : ℕ) (hk : 2 ≤ k) (θ lam C : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hlam : 1 < lam) (hC : 0 < C)
    (h : ∀ Y₀ : ℝ, ∃ Y ≥ Y₀, ∀ n : ℕ, 1 ≤ n → Y ≤ (n : ℝ) ^ k → (n : ℝ) ^ k ≤ Y ^ lam →
      G ((n : ℝ) ^ k) ≤ C * ((n : ℝ) ^ k) ^ θ) :
    ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re ≤ θ := by
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  -- the window exponent `1 + 1/r < λ`
  obtain ⟨r, hr1, hrlam⟩ : ∃ r : ℕ, 1 ≤ r ∧ 1 + 1 / (r : ℝ) < lam := by
    obtain ⟨r, hr⟩ := exists_nat_gt (1 / (lam - 1))
    have hpos : 0 < 1 / (lam - 1) := by have := sub_pos.2 hlam; positivity
    have hr0 : (0 : ℝ) < r := hpos.trans hr
    refine ⟨r, by exact_mod_cast hr0, ?_⟩
    have h1 : 1 / (r : ℝ) < lam - 1 := by
      rw [div_lt_iff₀ hr0]
      rw [div_lt_iff₀ (sub_pos.2 hlam)] at hr
      linarith
    linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  obtain ⟨lam', hlam'⟩ : ∃ lam' : ℝ, lam' = 1 + 1 / (r : ℝ) := ⟨_, rfl⟩
  have hlam'1 : 1 < lam' := by rw [hlam']; have : 0 < 1 / (r : ℝ) := by positivity
                               linarith
  have hδ : 0 < lam - lam' := by rw [hlam']; linarith
  -- apply sparse sampling with `κ = 1/k` and `K = k 2^{k-1}`
  refine sparse_sampling θ lam' (1 / (k : ℝ)) C (k * 2 ^ (k - 1)) hθ0 hθ1 hlam'1 (by positivity)
    (by rw [div_lt_one hk0]; linarith) hC (by positivity) ?_
  intro Y₀
  -- the threshold beyond which `(2 Y^{1/(rk)})^{(r+1)k} ≤ Y^λ`
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((2 : ℝ) ^ ((r + 1) * k)) ^ (1 / (lam - lam')) := ⟨_, rfl⟩
  obtain ⟨Y, hY, hG⟩ := h (max (max Y₀ 1) T)
  have hY0 : Y₀ ≤ Y := (le_max_left _ _).trans ((le_max_left _ _).trans hY)
  have hY1 : 1 ≤ Y := (le_max_right _ _).trans ((le_max_left _ _).trans hY)
  have hYT : T ≤ Y := (le_max_right _ _).trans hY
  have hYpos : 0 < Y := by linarith
  have hrk : (0 : ℝ) < (r : ℝ) * k := by positivity
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ⌈Y ^ (1 / ((r : ℝ) * k))⌉₊ := ⟨_, rfl⟩
  have hroot1 : 1 ≤ Y ^ (1 / ((r : ℝ) * k)) := Real.one_le_rpow hY1 (by positivity)
  have ha_ge : Y ^ (1 / ((r : ℝ) * k)) ≤ a := by rw [ha]; exact Nat.le_ceil _
  have ha_lt : (a : ℝ) < Y ^ (1 / ((r : ℝ) * k)) + 1 := by
    rw [ha]; exact Nat.ceil_lt_add_one (by linarith)
  have ha1 : (1 : ℝ) ≤ a := hroot1.trans ha_ge
  have ha1' : 1 ≤ a := by exact_mod_cast ha1
  have ha0 : (0 : ℝ) ≤ a := by linarith
  -- `W = a^{rk} ≥ Y`
  have hWY : Y ≤ ((a ^ r : ℕ) : ℝ) ^ k := by
    have h1 : Y = (Y ^ (1 / ((r : ℝ) * k))) ^ (r * k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
      have : 1 / ((r : ℝ) * k) * ((r * k : ℕ) : ℝ) = 1 := by push_cast; field_simp
      rw [this, Real.rpow_one]
    have h2 : ((a ^ r : ℕ) : ℝ) ^ k = (a : ℝ) ^ (r * k) := by push_cast; rw [← pow_mul]
    rw [h2]
    calc Y = (Y ^ (1 / ((r : ℝ) * k))) ^ (r * k) := h1
      _ ≤ (a : ℝ) ^ (r * k) := pow_le_pow_left₀ (by linarith) ha_ge _
  -- the top `a^{(r+1)k} ≤ Y^λ`
  have htop : (a : ℝ) ^ ((r + 1) * k) ≤ Y ^ lam := by
    have h1 : (a : ℝ) ≤ 2 * Y ^ (1 / ((r : ℝ) * k)) := by linarith
    have h2 : (a : ℝ) ^ ((r + 1) * k) ≤ (2 * Y ^ (1 / ((r : ℝ) * k))) ^ ((r + 1) * k) :=
      pow_le_pow_left₀ ha0 h1 _
    have h3 : (Y ^ (1 / ((r : ℝ) * k))) ^ ((r + 1) * k) = Y ^ lam' := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
      congr 1
      rw [hlam']; push_cast; field_simp
    have h4 : (2 : ℝ) ^ ((r + 1) * k) ≤ Y ^ (lam - lam') := by
      have h5 : T ^ (lam - lam') ≤ Y ^ (lam - lam') :=
        Real.rpow_le_rpow (by rw [hT]; positivity) hYT hδ.le
      have h6 : T ^ (lam - lam') = (2 : ℝ) ^ ((r + 1) * k) := by
        rw [hT, ← Real.rpow_mul (by positivity)]
        have : 1 / (lam - lam') * (lam - lam') = 1 := by field_simp
        rw [this, Real.rpow_one]
      linarith
    calc (a : ℝ) ^ ((r + 1) * k) ≤ (2 * Y ^ (1 / ((r : ℝ) * k))) ^ ((r + 1) * k) := h2
      _ = 2 ^ ((r + 1) * k) * Y ^ lam' := by rw [mul_pow, h3]
      _ ≤ Y ^ (lam - lam') * Y ^ lam' :=
          mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hYpos.le _)
      _ = Y ^ lam := by rw [← Real.rpow_add hYpos]; congr 1; ring
  -- the mesh
  have hpowle : a ^ r ≤ a ^ (r + 1) := Nat.pow_le_pow_right ha1' (Nat.le_succ r)
  refine ⟨((a ^ r : ℕ) : ℝ) ^ k, hY0.trans hWY, a ^ (r + 1) - a ^ r,
    fun i => ((a ^ r + i : ℕ) : ℝ) ^ k, by simp, ?_, ?_, ?_⟩
  · -- the last node is `W^{λ'}`
    have h1 : a ^ r + (a ^ (r + 1) - a ^ r) = a ^ (r + 1) := Nat.add_sub_cancel' hpowle
    simp only [h1]
    push_cast
    rw [← pow_mul, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha0]
    congr 1
    rw [hlam']; push_cast; field_simp
  · intro i _
    have hn1 : (1 : ℝ) ≤ ((a ^ r + i : ℕ) : ℝ) := by
      have : 1 ≤ a ^ r + i := (Nat.one_le_pow _ _ ha1').trans (Nat.le_add_right _ _)
      exact_mod_cast this
    have hcast : ((a ^ r + (i + 1) : ℕ) : ℝ) = ((a ^ r + i : ℕ) : ℝ) + 1 := by push_cast; ring
    constructor
    · dsimp only
      rw [hcast]
      exact pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
    · dsimp only
      rw [hcast]
      exact pow_succ_sub_pow_le hk1 hn1
  · intro i hi
    have hn1 : 1 ≤ a ^ r + i := (Nat.one_le_pow _ _ ha1').trans (Nat.le_add_right _ _)
    have hlow : Y ≤ ((a ^ r + i : ℕ) : ℝ) ^ k := by
      refine hWY.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _)
      exact_mod_cast Nat.le_add_right _ _
    have hup : ((a ^ r + i : ℕ) : ℝ) ^ k ≤ Y ^ lam := by
      have h1 : a ^ r + i ≤ a ^ (r + 1) := by omega
      have h2 : ((a ^ r + i : ℕ) : ℝ) ≤ ((a ^ (r + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((a ^ (r + 1) : ℕ) : ℝ) ^ k = (a : ℝ) ^ ((r + 1) * k) := by
        push_cast; rw [← pow_mul]
      calc ((a ^ r + i : ℕ) : ℝ) ^ k ≤ ((a ^ (r + 1) : ℕ) : ℝ) ^ k :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _
        _ = (a : ℝ) ^ ((r + 1) * k) := h3
        _ ≤ Y ^ lam := htop
    exact hG _ hn1 hlow hup

end JustRH
